module

public import Millipede.Examples.Kv.KvProto
public import Millipede.Examples.Kv.KvWire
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

/-- The requests before this index are puts, of the keys `A`, `B`, `C` and `D`. -/
public abbrev puts : UInt8 := 4

/-- The index of the get of a key never put, after a get of each key put. -/
public abbrev getMissing : UInt8 := 8

/-- The index of the request for statistics, which the request to quit follows. -/
public abbrev getStats : UInt8 := 9

/-- The wire bytes of request `k`, matching `request`. -/
@[expose] public def reqBytes (k : UInt8) : List UInt8 :=
  if k < puts then [0, 12, opPut, 0, 0, 0, k, 0, 1, 0, 2, 'A' +% k, '0' +% k, 'a' +% k]
  else if k < getStats then [0, 10, opGet, 0, 0, 0, k, 0, 1, 0, 0,
    if k < getMissing then 'A' +% (k -% puts) else 'Z']
  else [0, 9, if k == getStats then opStats else opQuit, 0, 0, 0, k, 0, 0, 0, 0]

/-- The transmit buffer holds the bytes of request `k` at its first indices. -/
@[expose] public def ReqBuf (tx : Arr UInt8 bufLen) (k : Nat) : Prop :=
  tx[0] = 0 ∧ tx[3] = 0 ∧ tx[4] = 0 ∧ tx[5] = 0 ∧ tx[6] = UInt8.ofNat k ∧ tx[7] = 0 ∧ tx[9] = 0 ∧
  if k < puts.toNat then
    tx[1] = 12 ∧ tx[2] = opPut ∧ tx[8] = 1 ∧ tx[10] = 2 ∧
    tx[11] = 'A' +% UInt8.ofNat k ∧ tx[12] = '0' +% UInt8.ofNat k ∧ tx[13] = 'a' +% UInt8.ofNat k
  else if k < getStats.toNat then
    tx[1] = 10 ∧ tx[2] = opGet ∧ tx[8] = 1 ∧ tx[10] = 0 ∧
    tx[11] = (if k < getMissing.toNat then 'A' +% (UInt8.ofNat k -% puts) else 'Z')
  else
    tx[1] = 9 ∧ tx[2] = (if k == getStats.toNat then opStats else opQuit) ∧ tx[8] = 0 ∧ tx[10] = 0

/-- The effect of `sent` on the outgoing request state. -/
@[expose] public def SentRel (c : Conn) (b : Nat) (c' : Conn) : Prop :=
  c'.tx = c.tx ∧
  c'.txPos = (if c.txPos < bufLen then c.txPos + 1 else bufLen) ∧
  (c.out.hdr = 0 → c'.sending = true ∧ c'.next = c.next ∧ c'.out.hdr = 1 ∧ c'.out.hi = b) ∧
  (c.out.hdr = 1 →
    (c.out.hi * 256 + b = 0 → c'.sending = false ∧ c'.next = c.next +% 1) ∧
    (c.out.hi * 256 + b ≠ 0 → c'.sending = true ∧ c'.next = c.next ∧ c'.out.hdr = 2 ∧
      c'.out.left = c.out.hi * 256 + b)) ∧
  (c.out.hdr = 2 →
    (c.out.left ≤ 1 → c'.sending = false ∧ c'.next = c.next +% 1) ∧
    (1 < c.out.left → c'.sending = true ∧ c'.next = c.next ∧ c'.out.hdr = 2 ∧
      c'.out.left = c.out.left - 1))

/-- The effect of `receive` on the outgoing request state. -/
@[expose] public def RecvRel (c c' : Conn) : Prop :=
  c'.next = c.next ∧
  (c'.sending = true → ReqBuf c'.tx c'.next.toNat ∧ c'.txPos = 0 ∧ c'.out.hdr = 0) ∧
  (c'.sending = false → c'.tx = c.tx ∧ c'.txPos = c.txPos ∧ c'.out = c.out)

/-- What `clientInit` establishes for stream-end tracking. -/
@[expose] public def InitEnds (r' : Client) (events : List Event) : Prop :=
  Spec.writes events = [] ∧
  ⟨.toServer, .close⟩ ∉ Trace.Monitor.view kvPort .client events ∧
  r'.conn.next = 0 ∧
  (Trace.Always readByte.Assumption events →
    (r'.closed = true → r'.conn.sending = false ∧
      ⟨.toClient, .eof⟩ ∈ Trace.Monitor.view kvPort .client events) ∧
    (r'.closed = false → r'.conn.sending = false ∧ r'.conn.out.hdr = 0))

/-- What `act` preserves for stream-end tracking. -/
@[expose] public def StepEnds (r r' : Client) (events : List Event) : Prop :=
  Spec.writes events =
    (if r.closed = false ∧ r.conn.sending = true ∧ ¬(r.conn.out.hdr = 0 ∧ requests ≤ r.conn.next)
     then [if hp : r.conn.txPos < bufLen then (r.conn.tx[r.conn.txPos]'hp).toNat else 0]
     else []) ∧
  (⟨.toServer, .close⟩ ∈ Trace.Monitor.view kvPort .client events →
    r.closed = true ∨ (r.conn.sending = true ∧ r.conn.out.hdr = 0 ∧ requests ≤ r.conn.next)) ∧
  (Trace.Always readByte.Assumption events →
    (r.closed = true → r'.closed = true ∧ r'.conn = r.conn) ∧
    (r.closed = false → r.conn.sending = true → r.conn.out.hdr = 0 → requests ≤ r.conn.next →
      r'.closed = true ∧ r'.conn = r.conn) ∧
    (r'.closed = true → r.closed = true ∨
      (r.conn.sending = true ∧ r.conn.out.hdr = 0 ∧ requests ≤ r.conn.next) ∨
      (⟨.toClient, .eof⟩ ∈ Trace.Monitor.view kvPort .client events ∧
        r'.conn.next = r.conn.next ∧ r'.conn.sending = r.conn.sending ∧
        r'.conn.out = r.conn.out ∧ r'.conn.tx = r.conn.tx ∧ r'.conn.txPos = r.conn.txPos)) ∧
    (r.closed = false → r.conn.sending = true → ¬(r.conn.out.hdr = 0 ∧ requests ≤ r.conn.next) →
      r'.closed = false ∧
      SentRel r.conn
        (if hp : r.conn.txPos < bufLen then (r.conn.tx[r.conn.txPos]'hp).toNat else 0) r'.conn) ∧
    (r.closed = false → r.conn.sending = false → r'.closed = false →
      RecvRel r.conn r'.conn))

/-- A trace ends cleanly for `kvClient`: the client conforms to `clientProtocol`, writes no bytes
after its quit request, and closes only after seeing end-of-input or completing its quit request. -/
@[expose] public def ClientEnds (t : List Event) : Prop :=
  clientProtocol.Accepts t ∧
  Spec.NoBytesAfterQuit (Spec.writes t) ∧
  (∀ pre rest, Trace.Monitor.view kvPort .client t = pre ++ ⟨.toServer, .close⟩ :: rest →
    ⟨.toClient, .eof⟩ ∈ pre ∨ Spec.hasQuitFrame (Spec.writes t) = true)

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

-- write request `k` into `tx`: four puts of a key of one byte and a value of two, a get of each, a
-- get of a key never put, a request for statistics and a request to quit. The bytes are the frame's
-- length, the opcode, the identifier `k`, the lengths of the key and the value, the key and the
-- value. A writer would state this as an encoding, but the automation did not prove the run of
-- `putU16` calls that wrote the header, so the bytes are placed by index.
set_option mp.autoProve false in
mp def request (tx : &mut Arr UInt8 bufLen) (k : UInt8) ensures ReqBuf tx' k : Unit := do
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

mp prove request by
  mp_vcgen
  mp_case obligation => omega
  all_goals
    mp_split_hyps
    simp only [request.Post, ReqBuf, Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte,
      decide_eq_true_eq, UInt8.lt_iff_toNat_lt, UInt8.ofNat_toNat, beq_iff_eq,
      puts, getStats, getMissing, opPut, opGet, opStats, opQuit] at *
    try simp_all
    try grind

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
attribute [local grind =] Conn.phase Frame.sendPhase Frame.recvPhase Phase.write Conn.Wf Frame.Wf
  RecvRel in
mp def receive (c : &mut Conn) (b : UInt8) requires c.Wf ∧ c.sending = false
    ensures c'.Wf ∧ c.phase.write b = some c'.phase ∧ RecvRel c c' ∧
      (c.inp.hdr = 0 → c'.sending = false) : Unit := do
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
attribute [local grind =] Conn.phase Frame.sendPhase Frame.recvPhase Phase.read Conn.Wf Frame.Wf
  SentRel in
mp def sent (c : &mut Conn) (b : UInt8) requires c.Wf ∧ c.sending = true
    ensures c'.Wf ∧ c.phase.read b = some c'.phase ∧ SentRel c b c' : Unit := do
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
open Std.WP in
private theorem exit_triple_01 (ctx : Core.Ctx) (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall 60) exit.sig [Data.toVal status] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (status = 0 ∨ status = 1)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = .syscall 60)
      Lean.Order.bot := by
  apply Std.WP.Triple.intro
  rintro (rfl | rfl)
  · obtain ⟨v, hv, res⟩ := Triple.option_some (exit_triple ctx 0 w) rfl
    rw [hv]; exact res
  · have hbase := @Effect.extern_triple UInt64 ctx (.syscall 60) exit.sig
      [Data.toVal (1 : UInt64)] w (fun x : UInt64 => (Data.toVal x, []))
      (.syscall 60) (fun _ _ => rfl)
    have h1 : Memory.natBytes 1 8 = [1, 0, 0, 0, 0, 0, 0, 0] := by decide
    have hpre : ∃ r, ctx.callExtern (.syscall 60) exit.sig [Data.toVal (1 : UInt64)] w = some r ∧
        ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
      rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
      · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
          exit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
          Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
          Core.Width.bytes, Data.toVal_u64, UInt64.toNat_one, h1,
          Core.Layout.bytesToNat, Millipede.Effect.exists_toNat_u64]
        exact Nat.mod_lt _ (by decide)
      · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
          exit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
          Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
          Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
          Millipede.Effect.exists_toNat_u64]
        exact Nat.mod_lt _ (by decide)
    obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
    rw [hv]
    obtain ⟨_, _, _, _, hworld, -⟩ := Effect.callExtern_answered hr
    exact ⟨_, hw.trans hworld, rfl⟩

private theorem client_close_not_put {e : Event} (hn : e.call.name = putName)
    {b : Nat} (ha : e.call.args = [b]) :
    ⟨.toServer, .close⟩ ∉ Trace.Monitor.view kvPort .client [e] := by
  simp [Trace.Monitor.view, kvPort, Trace.Role.msg, hn, ha]

private theorem client_close_not_read {e : Event} (hn : e.call.name = readName) :
    ⟨.toServer, .close⟩ ∉ Trace.Monitor.view kvPort .client [e] := by
  by_cases hlt : e.answer.result % 2 ^ 64 < 256
  · simp [Trace.Monitor.view, kvPort, Trace.Role.msg, hn, hlt]
  · by_cases heq : e.answer.result % 2 ^ 64 = 256 <;>
      simp [Trace.Monitor.view, kvPort, Trace.Role.msg, hn, hlt, heq]

private theorem wroteOf_exit {e : Event} (hex : e.call.name = .syscall 60) :
    Spec.wroteOf e = [] := by
  simp [Spec.wroteOf, hex, putName]

private theorem wroteOf_read {e : Event} (hn : e.call.name = readName) :
    Spec.wroteOf e = [] := by
  simp [Spec.wroteOf, hn, readName]

private theorem wroteOf_put {e : Event} (hp1 : e.call.name = putName) {b : Nat}
    (hp2 : e.call.args = [b]) : Spec.wroteOf e = [b] := by
  simp [Spec.wroteOf, hp1, hp2]

private theorem client_act_closed {r : Client} {e : Event}
    (hwf : r.Wf) (hcl : r.closed = true) (hex : e.call.name = .syscall 60) :
    r.Wf ∧ (Trace.Always readByte.Assumption [e] →
      clientProtocol.run (phaseOf r) [e] = some (phaseOf r)) ∧ StepEnds r r [e] := by
  refine ⟨hwf, fun _ => ?_, ?_⟩
  · simp only [phaseOf, hcl, ↓reduceIte]
    monitor_step
    simp [hex]
  · simp [StepEnds, Spec.writes, wroteOf_exit hex, Trace.Monitor.view, kvPort, Trace.Role.msg,
      hex, hcl]

private theorem client_act_quit {r r' : Client} {e : Event}
    (hwf : r.Wf) (hcl : r.closed = false) (hsnd : r.conn.sending = true)
    (hhdr : r.conn.out.hdr = 0) (hreq : requests.toNat ≤ r.conn.next.toNat)
    (hrc' : r'.closed = true) (hcon' : r'.conn = r.conn) (hex : e.call.name = .syscall 60) :
    r'.Wf ∧ (Trace.Always readByte.Assumption [e] →
      clientProtocol.run (phaseOf r) [e] = some (phaseOf r')) ∧ StepEnds r r' [e] := by
  have hreq' : requests ≤ r.conn.next := UInt8.le_iff_toNat_le.mpr hreq
  have hwf' : r'.Wf := by simpa only [Client.Wf, hcon'] using hwf
  refine ⟨hwf', fun _ => ?_, ?_⟩
  · simp only [phaseOf, hcl, hrc', hsnd, Conn.phase, Frame.sendPhase, hhdr,
      Bool.false_eq_true, ↓reduceIte]
    monitor_step
    simp [hex]
  · simp [StepEnds, Spec.writes, wroteOf_exit hex, Trace.Monitor.view, kvPort, Trace.Role.msg,
      hex, hcl, hsnd, hhdr, hreq', hrc', hcon']

private theorem client_act_put {r r' : Client} {b : UInt8} {e : Event}
    (_hwf : r.Wf) (hcl : r.closed = false) (hsnd : r.conn.sending = true)
    (hneq : ¬(r.conn.out.hdr = 0 ∧ requests.toNat ≤ r.conn.next.toNat))
    (hsent : sent.Post r.conn b () r'.conn)
    (hb : b.toNat = if hp : r.conn.txPos < bufLen then (r.conn.tx[r.conn.txPos]'hp).toNat else 0)
    (hrc' : r'.closed = false)
    (hp1 : e.call.name = putName)
    (hp2 : e.call.args = [b.toNat]) :
    r'.Wf ∧ (Trace.Always readByte.Assumption [e] →
      clientProtocol.run (phaseOf r) [e] = some (phaseOf r')) ∧ StepEnds r r' [e] := by
  have hneq' : ¬(r.conn.out.hdr = 0 ∧ requests ≤ r.conn.next) := by
    intro ⟨h1, h2⟩; exact hneq ⟨h1, UInt8.le_iff_toNat_le.mp h2⟩
  have hblt : b.toNat < 256 := b.toNat_lt
  have hne : putName ≠ readName := by decide
  refine ⟨hsent.1, fun _ => ?_, ?_⟩
  · simp only [phaseOf, hcl, hrc', Bool.false_eq_true, ↓reduceIte]
    monitor_step
    simp only [hp1, hp2, hne, ↓reduceIte, List.length_cons, List.length_nil,
      List.headD_cons, hblt]
    simpa only [Scalar.toNat_u8] using hsent.2.1
  · have hcnot := client_close_not_put hp1 hp2
    simp only [StepEnds, Spec.writes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      wroteOf_put hp1 hp2, hcl, hsnd, hneq', hb, Bool.false_eq_true]
    refine ⟨rfl, fun hcl_s => absurd hcl_s hcnot, fun _ =>
      ⟨fun ht => by simp_all, fun _ _ _ hle => absurd ⟨‹_›, hle⟩ hneq',
        fun hf => by simp_all, fun _ _ _ => ⟨hrc', hb ▸ hsent.2.2⟩,
        fun _ hf => by simp_all⟩⟩

private theorem client_act_eof {r r' : Client} {e : Event}
    (hwf : r.Wf) (hcl : r.closed = false) (hnsnd : r.conn.sending = false)
    (hrc' : r'.closed = true) (hcon' : r'.conn = { r.conn with bad := true })
    (hn : e.call.name = readName)
    (h256 : readByte.Assumption e → e.answer.result % 2 ^ 64 = 256) :
    r'.Wf ∧ (Trace.Always readByte.Assumption [e] →
      clientProtocol.run (phaseOf r) [e] = some (phaseOf r')) ∧ StepEnds r r' [e] := by
  have hwf' : r'.Wf := by simpa only [Client.Wf, Conn.Wf, hcon'] using hwf
  have hcnot := client_close_not_read hn
  refine ⟨hwf', fun ha => ?_, ?_⟩
  · have heq := h256 (by simpa [Trace.always_cons, Trace.always_nil] using ha)
    simp only [phaseOf, hcl, hrc', Bool.false_eq_true, ↓reduceIte]
    monitor_step
    simp [hn, heq]
  · simp only [StepEnds, Spec.writes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      wroteOf_read hn, hcl, hnsnd, Bool.false_eq_true]
    refine ⟨rfl, fun hcl_s => absurd hcl_s hcnot, fun ha => ?_⟩
    have heq := h256 (by simpa [Trace.always_cons, Trace.always_nil] using ha)
    simp [Trace.Monitor.view, kvPort, Trace.Role.msg, hn, heq, hcon', hrc', hnsnd]

private theorem client_act_recv {r r' : Client} {c : UInt64} {e : Event}
    (hcl : r.closed = false) (hnsnd : r.conn.sending = false)
    (hrecv : receive.Post r.conn c.toUInt8 () r'.conn) (hrc' : r'.closed = false)
    (hn : e.call.name = readName) (hcres : c.toNat = e.answer.result % 2 ^ 64)
    (hclt : ¬256 ≤ c.toNat) :
    r'.Wf ∧ (Trace.Always readByte.Assumption [e] →
      clientProtocol.run (phaseOf r) [e] = some (phaseOf r')) ∧ StepEnds r r' [e] := by
  have hlt : e.answer.result % 2 ^ 64 < 256 := by omega
  have h2 : c.toUInt8.toNat = e.answer.result % 2 ^ 64 := by
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega : c.toNat < 256), hcres]
  have hcnot := client_close_not_read hn
  refine ⟨hrecv.1, fun _ => ?_, ?_⟩
  · simp only [phaseOf, hcl, hrc', Bool.false_eq_true, ↓reduceIte]
    monitor_step
    simp only [hn, hlt, ↓reduceIte]
    have hph := hrecv.2.1
    simp only [h2] at hph
    exact hph
  · simp [StepEnds, Spec.writes, wroteOf_read hn, hcl, hnsnd, hrc', hcnot, hrecv.2.2.1]

set_option mp.autoProve false in
mp def act (r : &mut Client) (io : &Cap "stdio") (proc : &Cap "proc") effects [stdio, proc]
    events [stdio ≤ 2, proc ≤ 2] requires r.Wf
    ensures r'.Wf ∧ (Trace.Always readByte.Assumption events →
      clientProtocol.run (phaseOf r) events = some (phaseOf r')) ∧ StepEnds r r' events : Unit := do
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

mp prove act by
  intro __mp_ctx _ __mp_w r
  have hexit := exit_triple_01 __mp_ctx
  have hput := putByte_triple __mp_ctx
  have hread := readByte_triple __mp_ctx
  mp_vcgen [Millipede.Spec.bind_ite, hexit, hput, hread]
  all_goals
    try simp only [beq_iff_eq, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt64.reduceToNat] at *
  mp_case pre =>
    try simp only [act.Pre, Client.Wf, Conn.Wf, Frame.Wf, sent.Pre, receive.Pre] at *
    all_goals first | exact trivial | (by_cases hbad : r.conn.bad <;> simp [hbad]) | grind
  mp_case obligation =>
    try simp only [act.Pre, Client.Wf, Conn.Wf, Frame.Wf] at *
    all_goals omega
  mp_case post =>
    first
    | (simp only [or_true, true_or]; done)
    | · mp_split_hyps
        subst_vars
        try simp only [act.Post]
        first
        | refine ⟨[_], rfl, client_act_closed ‹_› ‹_› ‹_›⟩
        | refine ⟨[_], rfl,
            client_act_quit ‹_› (Bool.eq_false_iff.mpr ‹_›) ‹_› (by grind) (by grind)
            rfl rfl ‹_›⟩
        | refine ⟨[_], rfl, client_act_put ‹_› (Bool.eq_false_iff.mpr ‹_›) ‹_› (by grind)
            ‹_› (by first | simp [*] | (split <;> simp [*])) (by simp [*]) ‹_› ‹_›⟩
        | refine ⟨[_], rfl, client_act_eof ‹_› (Bool.eq_false_iff.mpr ‹_›)
            (Bool.eq_false_iff.mpr ‹_›) rfl rfl ‹_›
            (fun ha => by have hle := (by assumption : readByte.Assumption _ → _ ≤ 256) ha; omega)⟩
        | refine ⟨[_], rfl, client_act_recv (Bool.eq_false_iff.mpr ‹_›)
            (Bool.eq_false_iff.mpr ‹_›) ‹_› (by simp [*]) ‹_› ‹_› ‹_›⟩
        | (exfalso; grind)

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
mp def setup (c : &mut Conn)
    ensures c'.Wf ∧ c'.sending = false ∧ c'.phase = .owed ∧ c'.next = 0 ∧ c'.out.hdr = 0 ∧
      c'.txPos = 0 ∧ c'.inp.hdr = 0 : Unit := do
  greet (&mut c)
  c.bad := false
  c.sending := false
  c.next := 0
  c.inp.hdr := 0
  c.out.hdr := 0
  c.txPos := 0

private theorem client_init_eof {c0 c_setup : Conn} {r' : Client} {e : Event}
    (hsetup : setup.Post c0 () c_setup) (hrc' : r'.closed = true)
    (hcon' : r'.conn = { c_setup with bad := true }) (hn : e.call.name = readName)
    (h256 : readByte.Assumption e → e.answer.result % 2 ^ 64 = 256) :
    r'.Wf ∧ (Trace.Always readByte.Assumption [e] →
      clientProtocol.run .owed [e] = some (phaseOf r')) ∧ InitEnds r' [e] := by
  have hwf' : r'.Wf := by simpa only [Client.Wf, Conn.Wf, hcon'] using hsetup.1
  have hcnot := client_close_not_read hn
  refine ⟨hwf', fun ha => ?_, ?_⟩
  · have heq := h256 (by simpa [Trace.always_cons, Trace.always_nil] using ha)
    simp only [phaseOf, hrc', ↓reduceIte]
    monitor_step
    simp [hn, heq]
  · simp [InitEnds, Spec.writes, wroteOf_read hn, hcon', hsetup.2.2.2.1, hcnot]
    intro ha
    have heq := h256 (by simpa [Trace.always_cons, Trace.always_nil] using ha)
    refine ⟨fun _ => ⟨hsetup.2.1, ?_⟩, fun ht => by simp [hrc'] at ht⟩
    simp [Trace.Monitor.view, kvPort, Trace.Role.msg, hn, heq]

private theorem client_init_recv {c0 c_setup : Conn} {r' : Client} {c : UInt64} {e : Event}
    (hsetup : setup.Post c0 () c_setup) (hrecv : receive.Post c_setup c.toUInt8 () r'.conn)
    (hrc' : r'.closed = false) (hn : e.call.name = readName)
    (hcres : c.toNat = e.answer.result % 2 ^ 64) (hclt : ¬256 ≤ c.toNat) :
    r'.Wf ∧ (Trace.Always readByte.Assumption [e] →
      clientProtocol.run .owed [e] = some (phaseOf r')) ∧ InitEnds r' [e] := by
  have hlt : e.answer.result % 2 ^ 64 < 256 := by omega
  have h2 : c.toUInt8.toNat = e.answer.result % 2 ^ 64 := by
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega : c.toNat < 256), hcres]
  have hcnot := client_close_not_read hn
  refine ⟨hrecv.1, fun _ => ?_, ?_⟩
  · simp only [phaseOf, hrc', Bool.false_eq_true, ↓reduceIte]
    monitor_step
    simp only [hn, hlt, ↓reduceIte]
    have hph : c_setup.phase = .owed := hsetup.2.2.1
    rw [← hph]
    have hrph := hrecv.2.1
    simp only [h2] at hrph
    exact hrph
  · refine ⟨by simp [Spec.writes, wroteOf_read hn], hcnot, hrecv.2.2.1.1.trans hsetup.2.2.2.1,
      fun _ => ⟨fun ht => by simp [hrc'] at ht, fun _ => ?_⟩⟩
    have hsf := hrecv.2.2.2 hsetup.2.2.2.2.2.2
    exact ⟨hsf, (hrecv.2.2.1.2.2 hsf).2.2 ▸ hsetup.2.2.2.2.1⟩

-- set the client up and read the first byte of the greeting
set_option mp.autoProve false in
public mp def clientInit (r : &mut Client) (io : &Cap "stdio") effects [stdio] events [stdio ≤ 1]
    ensures r'.Wf ∧ (Trace.Always readByte.Assumption events →
      clientProtocol.run .owed events = some (phaseOf r')) ∧ InitEnds r' events : Unit := do
  r.closed := false
  setup (&mut r.conn)
  let c := readByte stdinFd
  if c ≥ endOfInput then
    r.conn.bad := true
    r.closed := true
    return
  receive (&mut r.conn) c.toUInt8

mp prove clientInit by
  intro __mp_ctx _ __mp_w r
  have hread := readByte_triple __mp_ctx
  mp_vcgen [Millipede.Spec.bind_ite, hread]
  all_goals
    try simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *
  mp_case pre =>
    try simp only [setup.Pre] at *
    try simp only [setup.Post, receive.Pre] at *
    all_goals first | exact trivial | (constructor <;> assumption) | grind
  mp_case obligation => omega
  mp_case post =>
    mp_split_hyps
    subst_vars
    try simp only [clientInit.Post]
  case post.then =>
    refine ⟨[_], rfl, client_init_eof ‹_› rfl rfl ‹_› ?_⟩
    exact fun ha => by
      have hle := (by assumption : readByte.Assumption _ → _ ≤ 256) ha
      omega
  case post.else =>
    refine ⟨[_], rfl, client_init_recv ‹_› ‹_› rfl ‹_› ‹_› ‹_›⟩

-- perform one action
public mp def clientStep (r : &mut Client) (io : &Cap "stdio") (proc : &Cap "proc")
    effects [stdio, proc] events [stdio ≤ 2, proc ≤ 2] requires r.Wf
    ensures r'.Wf ∧ (Trace.Always readByte.Assumption events →
      clientProtocol.run (phaseOf r) events = some (phaseOf r')) ∧ StepEnds r r' events : Unit := do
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
    ⟨Trace.Monitor.Conforms.init (post.2.1 (assumed_reads assumed)), post.1⟩
  preserves _ _ _ _ _ inv _ assumed post :=
    ⟨inv.1.step (post.2.1 (assumed_reads assumed)), post.1⟩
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

/-! ## Stream-end coupling invariant -/

/-- `ClientEnds` is closed under prefixes. -/
public theorem clientEnds_prefixClosed : Trace.PrefixClosed ClientEnds := by
  intro t p hp ⟨hacc, hnb, hcl⟩
  refine ⟨clientProtocol.accepts_prefixClosed t p hp hacc, ?_, ?_⟩
  · intro q hqp hq
    obtain ⟨r, rfl⟩ := hp
    have hqt : q <+: Spec.writes (p ++ r) :=
      hqp.trans ⟨Spec.writes r, (Spec.writes_append p r).symm⟩
    have heq := hnb q hqt hq
    have hle : q.length ≤ (Spec.writes p).length := hqp.length_le
    have hqlen : q.length = (Spec.writes p).length + (Spec.writes r).length := by
      rw [heq, Spec.writes_append, List.length_append]
    exact hqp.eq_of_length (by omega)
  · intro pre rest hview
    obtain ⟨r, rfl⟩ := hp
    have hview_t : Trace.Monitor.view kvPort .client (p ++ r) =
        pre ++ ⟨.toServer, .close⟩ :: (rest ++ Trace.Monitor.view kvPort .client r) := by
      rw [Spec.view_append, hview]
      simp [List.append_assoc]
    rcases hcl pre (rest ++ Trace.Monitor.view kvPort .client r) hview_t with heof | hquit
    · exact .inl heof
    · right
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Trace.Monitor.run_view hacc)
      rw [Spec.view_append, Trace.Monitor.run_append] at hs
      cases hp_run : kvGlobal.run kvGlobal.start (Trace.Monitor.view kvPort .client p) with
      | none => simp [hp_run] at hs
      | some mid =>
        simp only [hp_run, Option.bind_some] at hs
        have hmid : mid = .closed := by
          rw [hview, Trace.Monitor.run_append] at hp_run
          cases hpre_r : kvGlobal.run kvGlobal.start pre with
          | none => simp [hpre_r] at hp_run
          | some m0 =>
            rw [hpre_r, Option.bind_some, Trace.Monitor.run_cons] at hp_run
            have hst : kvGlobal.step m0 ⟨.toServer, .close⟩ = some .closed := by
              cases m0 <;> rfl
            rw [hst, Option.bind_some] at hp_run
            exact Spec.kvGlobal_run_from_closed hp_run
        subst hmid
        have hdata_r := (Spec.kvGlobal_closed_no_read hs).2
        have hwr : Spec.writes r = [] := by
          rw [← Spec.chunkBytes_toServer_client]
          simp [hdata_r]
        simpa [Spec.writes_append, hwr] using hquit

private theorem reqBytes_len (k : UInt8) :
    (reqBytes k).length = if k < puts then 14 else if k < getStats then 12 else 11 := by
  simp only [reqBytes]
  split <;> first | rfl | (split <;> rfl)

private theorem reqBytes_len_le (k : UInt8) : (reqBytes k).length ≤ 14 := by
  rw [reqBytes_len]; split <;> first | omega | (split <;> omega)

private theorem reqBytes_len_ge (k : UInt8) : 11 ≤ (reqBytes k).length := by
  rw [reqBytes_len]; split <;> first | omega | (split <;> omega)

private theorem reqBytes_get_of_ReqBuf {tx : Arr UInt8 bufLen} {k : UInt8} (hb : ReqBuf tx k.toNat)
    (i : Nat) (hi : i < (reqBytes k).length) :
    tx[i]'(Nat.lt_of_lt_of_le hi (Nat.le_trans (reqBytes_len_le k) (by decide))) =
      (reqBytes k)[i] := by
  rcases hb with ⟨h0, h3, h4, h5, h6, h7, h9, hrest⟩
  rw [UInt8.ofNat_toNat] at h6
  rw [reqBytes_len] at hi
  simp only [reqBytes, UInt8.lt_iff_toNat_lt, UInt8.ofNat_toNat, beq_iff_eq,
    UInt8.toNat_inj] at hrest hi ⊢
  split at hi <;> rename_i hlt1
  · simp only [hlt1, ↓reduceIte] at hrest ⊢
    rcases hrest with ⟨h1, h2, h8, h10, h11, h12, h13⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
        exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | omega
  · simp only [hlt1, ↓reduceIte] at hrest ⊢
    split at hi <;> rename_i hlt2
    · simp only [hlt2, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨h1, h2, h8, h10, h11⟩
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
        first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
          exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | omega
    · simp only [hlt2, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨h1, h2, h8, h10⟩
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
        first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
          exact h7 | exact h8 | exact h9 | exact h10 | omega

private theorem split_feed_bytes (fs : List Spec.Frame) (inp : Spec.Input) (bs : List Nat) :
    bs.foldl Spec.Split.feed ⟨fs, inp⟩ =
      ⟨fs ++ (bs.foldl Spec.Split.feed ⟨[], inp⟩).frames,
        (bs.foldl Spec.Split.feed ⟨[], inp⟩).input⟩ := by
  induction bs generalizing fs inp with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Spec.Split.feed]
    cases inp.feed b with
    | more nxt => exact ih fs nxt
    | frame len kept =>
      have h1 := ih (fs ++ [⟨len, kept⟩]) .idle
      have h2 := ih [⟨len, kept⟩] .idle
      dsimp only
      rw [h1]
      simp only [List.nil_append]
      rw [h2]
      try simp [List.append_assoc]

private theorem reqBytes_byte0 (k : UInt8) :
    ((reqBytes k)[0]'(by have := reqBytes_len_ge k; omega)).toNat = 0 := by
  simp only [reqBytes]
  split <;> first | rfl | (split <;> rfl)

private theorem hasQuitFrom_idle_of_take {k : UInt8} (_hk : k.toNat ≤ 10) (j : Nat)
    (hj : j < (reqBytes k).length) :
    Spec.hasQuitFrom .idle (((reqBytes k).take j).map UInt8.toNat) = false := by
  have h1 :
      ((reqBytes k)[1]'(by have := reqBytes_len_ge k; omega)).toNat = (reqBytes k).length - 2 := by
    simp only [reqBytes_len]
    simp only [reqBytes]
    split <;> first | rfl | (split <;> rfl)
  have h0 : ((reqBytes k)[0]'(by have := reqBytes_len_ge k; omega)).toNat = 0 := reqBytes_byte0 k
  have htake : ∀ len (l : List Nat), l.length = len + 2 → l[0]? = some 0 → l[1]? = some len →
      0 < len → j < len + 2 → Spec.hasQuitFrom .idle (l.take j) = false := by
    intro len l hl hl0 hl1 hpos hjl
    rcases l with _ | ⟨a, _ | ⟨b, body⟩⟩
    · simp at hl
    · simp at hl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hl0
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl1
      subst hl0 hl1
      rcases j with _ | _ | j'
      · simp [Spec.hasQuitFrom]
      · simp [Spec.hasQuitFrom, Spec.Input.feed]
      · have hne0 : ¬b = 0 := by omega
        simp only [List.take_succ_cons, Spec.hasQuitFrom, Spec.Input.feed, Nat.zero_mul,
          Nat.zero_add, hne0, ↓reduceIte]
        have : ∀ (pref : List Nat) (rem : Nat) (kept : List Nat),
            pref.length < rem →
            Spec.hasQuitFrom (.body b rem kept) pref = false := by
          intro pref rem kept hpr
          induction pref generalizing rem kept with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.length_cons] at hpr
            simp only [Spec.hasQuitFrom, Spec.Input.feed, show ¬rem ≤ 1 by omega, ↓reduceIte]
            exact ih (rem - 1) _ (by omega)
        apply this
        simp only [List.length_take]
        have : body.length = b := by simp at hl; omega
        omega
  have hlen := reqBytes_len_ge k
  rw [List.map_take]
  apply htake ((reqBytes k).length - 2) ((reqBytes k).map UInt8.toNat)
  · simp; omega
  · rw [List.getElem?_eq_getElem (by simp; omega)]; simp [h0]
  · rw [List.getElem?_eq_getElem (by simp; omega)]; simp [h1]
  · omega
  · omega

private theorem isQuitFrame_ne_five (len op : Nat) (rest : List Nat) (hop : op ≠ 5) :
    Spec.isQuitFrame ⟨len, op :: rest⟩ = false := by
  simp only [Spec.isQuitFrame, Spec.decode, List.headD]
  by_cases hlen : rest.length + 1 < 9
  · simp [hlen]
  · simp [hlen]
    by_cases hbad : 16 < Spec.num (List.take 2 (List.drop 4 rest)) ∨
        32 < Spec.num (List.take 2 (List.drop 6 rest)) ∨
        ¬rest.length + 1 =
          9 + Spec.num (List.take 2 (List.drop 4 rest)) + Spec.num (List.take 2 (List.drop 6 rest))
    · simp [hbad]
    · simp [hbad, hop]

private theorem foldl_feed_body_aux (fs : List Spec.Frame) (len rem : Nat)
    (kept body : List Nat) (hrem : body.length = rem) (hpos : 0 < rem)
    (hle : kept.length + rem ≤ Spec.frameMax) :
    (body.foldl Spec.Split.feed ⟨fs, .body len rem kept⟩) =
      ⟨fs ++ [⟨len, kept ++ body⟩], .idle⟩ := by
  induction body generalizing kept rem with
  | nil => simp at hrem; omega
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hr1 : rem = 1 := by simp at hrem; omega
      subst hr1
      have hlt : kept.length < Spec.frameMax := by omega
      simp [List.foldl_cons, List.foldl_nil, Spec.Split.feed, Spec.Input.feed, hlt]
    | cons y ys =>
      have hgt : ¬rem ≤ 1 := by simp at hrem; omega
      have hlt : kept.length < Spec.frameMax := by omega
      rw [List.foldl_cons, Spec.Split.feed]
      simp only [Spec.Input.feed, hlt, ↓reduceIte, hgt]
      rw [ih (rem - 1) (kept ++ [x]) (by simp at hrem ⊢; omega) (by simp at hrem ⊢; omega)
        (by simp; omega), List.append_assoc]
      rfl

private theorem hasQuitFrom_body_cons (len rem : Nat) (kept : List Nat) (x : Nat) (xs : List Nat) :
    Spec.hasQuitFrom (.body len rem kept) (x :: xs) =
      match (Spec.Input.body len rem kept).feed x with
      | .more next => Spec.hasQuitFrom next xs
      | .frame len kept => Spec.isQuitFrame ⟨len, kept⟩ || Spec.hasQuitFrom .idle xs := rfl

private theorem hasQuitFrom_body_aux (len rem : Nat) (kept body : List Nat)
    (hrem : body.length = rem) (hpos : 0 < rem) (hle : kept.length + rem ≤ Spec.frameMax) :
    Spec.hasQuitFrom (.body len rem kept) body = Spec.isQuitFrame ⟨len, kept ++ body⟩ := by
  induction body generalizing kept rem with
  | nil => simp at hrem; omega
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hr1 : rem = 1 := by simp at hrem; omega
      subst hr1
      have hlt : kept.length < Spec.frameMax := by omega
      simp [Spec.hasQuitFrom, Spec.Input.feed, hlt]
    | cons y ys =>
      have hgt : ¬rem ≤ 1 := by simp at hrem; omega
      have hlt : kept.length < Spec.frameMax := by omega
      rw [hasQuitFrom_body_cons]
      simp only [Spec.Input.feed, hlt, ↓reduceIte, hgt]
      rw [ih (rem - 1) (kept ++ [x]) (by simp at hrem ⊢; omega) (by simp at hrem ⊢; omega)
        (by simp; omega)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem split_and_quit_single_frame (b : Nat) (body : List Nat)
    (hlen : body.length = b) (hpos : 0 < b) (hle : b ≤ Spec.frameMax) :
    (Spec.split (0 :: b :: body)).input = .idle ∧
    Spec.hasQuitFrom .idle (0 :: b :: body) = Spec.isQuitFrame ⟨b, body⟩ := by
  have h1 : Spec.Split.feed (Spec.Split.feed ⟨[], .idle⟩ 0) b = ⟨[], .body b b []⟩ := by
    simp [Spec.Split.feed, Spec.Input.feed, Nat.ne_of_gt hpos]
  have h2 : (Spec.split (0 :: b :: body)).input = .idle := by
    simp only [Spec.split, List.foldl_cons, h1]
    rw [foldl_feed_body_aux [] b b [] body hlen hpos (by simpa using hle)]
  have hq : Spec.hasQuitFrom .idle (0 :: b :: body) = Spec.isQuitFrame ⟨b, body⟩ := by
    simp only [Spec.hasQuitFrom, Spec.Input.feed, Nat.zero_mul, Nat.zero_add,
      Nat.ne_of_gt hpos, ↓reduceIte]
    exact hasQuitFrom_body_aux b b [] body hlen hpos (by simpa using hle)
  exact ⟨h2, hq⟩

private theorem split_reqBytes_full {k : UInt8} (hk : k.toNat ≤ 10) :
    (Spec.split ((reqBytes k).map UInt8.toNat)).input = .idle ∧
    Spec.hasQuitFrom .idle ((reqBytes k).map UInt8.toNat) = decide (k.toNat = 10) := by
  have hk_cases : k < puts ∨ (puts ≤ k ∧ k < getStats) ∨ k = getStats ∨ k = 10 := by
    by_cases h1 : k < puts
    · exact .inl h1
    · by_cases h2 : k < getStats
      · exact .inr (.inl ⟨UInt8.not_lt.mp h1, h2⟩)
      · by_cases h3 : k = getStats
        · exact .inr (.inr (.inl h3))
        · by_cases h10 : k = 10
          · exact .inr (.inr (.inr h10))
          · exfalso
            have h1' : ¬k.toNat < 4 := by
              simpa [UInt8.lt_iff_toNat_lt, puts, UInt8.reduceToNat] using h1
            have h2' : ¬k.toNat < 9 := by
              simpa [UInt8.lt_iff_toNat_lt, getStats, UInt8.reduceToNat] using h2
            have h3' : k.toNat ≠ 9 := fun h => h3 (UInt8.toNat_inj.mp h)
            have h10' : k.toNat ≠ 10 := fun h => h10 (UInt8.toNat_inj.mp h)
            omega
  rcases hk_cases with h1 | ⟨hge, h2⟩ | rfl | rfl
  · have hnot : k.toNat ≠ 10 := by
      have h1' : k.toNat < 4 := by
        simpa [UInt8.lt_iff_toNat_lt, puts, UInt8.reduceToNat] using h1
      omega
    simp only [reqBytes, h1, ↓reduceIte, opPut, List.map_cons, List.map_nil, hnot, decide_false]
    have hs := split_and_quit_single_frame 12 [2, 0, 0, 0, k.toNat, 0, 1, 0, 2,
      ('A' +% k).toNat, ('0' +% k).toNat, ('a' +% k).toNat] rfl (by decide) (by decide)
    simpa [UInt8.reduceToNat, isQuitFrame_ne_five 12 2 _ (by decide)] using hs
  · have hnot1 : ¬k < puts := fun h => UInt8.not_lt.mpr hge h
    have hnot10 : k.toNat ≠ 10 := by
      have h2' : k.toNat < 9 := by
        simpa [UInt8.lt_iff_toNat_lt, getStats, UInt8.reduceToNat] using h2
      omega
    simp only [reqBytes, hnot1, h2, ↓reduceIte, opGet, List.map_cons, List.map_nil,
      hnot10, decide_false]
    have hs := split_and_quit_single_frame 10 [1, 0, 0, 0, k.toNat, 0, 1, 0, 0,
      (if k < getMissing then 'A' +% (k -% puts) else 'Z').toNat] rfl (by decide) (by decide)
    simpa [UInt8.reduceToNat, isQuitFrame_ne_five 10 1 _ (by decide)] using hs
  · have h09 : ((reqBytes getStats).map UInt8.toNat).take 2 = [0, 9] := by decide
    have hnot10 : getStats.toNat ≠ 10 := by decide
    rcases hd : ((reqBytes getStats).map UInt8.toNat).drop 2 with _ | ⟨op, rest⟩
    · have : (((reqBytes getStats).map UInt8.toNat).drop 2).length = 9 := by decide
      simp [hd] at this
    · have hlen9 : (op :: rest).length = 9 := by
        have hlen_drop : (((reqBytes getStats).map UInt8.toNat).drop 2).length = 9 := by decide
        simpa [hd] using hlen_drop
      have hop : op ≠ 5 := by
        have hhd5 : (((reqBytes getStats).map UInt8.toNat).drop 2).headD 0 ≠ 5 := by decide
        simpa [hd] using hhd5
      have hsplit : (reqBytes getStats).map UInt8.toNat = 0 :: 9 :: op :: rest := by
        rw [← List.take_append_drop 2 ((reqBytes getStats).map UInt8.toNat), h09, hd]
        rfl
      rw [hsplit]
      have hs := split_and_quit_single_frame 9 (op :: rest) hlen9 (by decide) (by decide)
      simpa [hnot10, isQuitFrame_ne_five 9 op rest hop] using hs
  · have hbytes : (reqBytes 10).map UInt8.toNat =
        [0, 9, 5, 0, 0, 0, 10, 0, 0, 0, 0] := by decide
    rw [hbytes]
    have hs :=
      split_and_quit_single_frame 9 [5, 0, 0, 0, 10, 0, 0, 0, 0] rfl (by decide) (by decide)
    have hq : Spec.isQuitFrame ⟨9, [5, 0, 0, 0, 10, 0, 0, 0, 0]⟩ = true := by decide
    simpa [hq] using hs

private theorem append_split_elem {α : Type} {a b pre rest : List α} {x : α}
    (h : a ++ b = pre ++ x :: rest) :
    (∃ r1, a = pre ++ x :: r1) ∨ (∃ p1, pre = a ++ p1 ∧ x ∈ b) := by
  induction a generalizing pre with
  | nil => exact .inr ⟨pre, rfl, by simp only [List.nil_append] at h; rw [h]; simp⟩
  | cons y ys ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact .inl ⟨ys, by rw [h.1]; rfl⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨r1, hr⟩ | ⟨p1, hp, hm⟩
      · exact .inl ⟨r1, by simp [h.1, hr]⟩
      · exact .inr ⟨p1, by simp [h.1, hp], hm⟩

/-- Trace invariant establishing `ClientEnds`. -/
@[expose] public def ClientEndsOk (r : Client) (t : List Event) : Prop :=
  clientProtocol.Conforms phaseOf r t ∧ r.Wf ∧
  r.conn.next.toNat ≤ requests.toNat ∧
  (r.conn.sending = true → r.conn.next.toNat < requests.toNat →
    ReqBuf r.conn.tx r.conn.next.toNat ∧
    r.conn.txPos < (reqBytes r.conn.next).length ∧
    r.conn.out.hdr = (if r.conn.txPos = 0 then 0 else if r.conn.txPos = 1 then 1 else 2) ∧
    (r.conn.txPos = 1 → r.conn.out.hi = 0) ∧
    (2 ≤ r.conn.txPos → r.conn.out.left = (reqBytes r.conn.next).length - r.conn.txPos) ∧
    ∃ prev, prev ++ ((reqBytes r.conn.next).take r.conn.txPos).map UInt8.toNat = Spec.writes t ∧
      Spec.hasQuitFrame prev = false ∧ (Spec.split prev).input = .idle) ∧
  (r.conn.sending = true → requests.toNat ≤ r.conn.next.toNat → r.conn.out.hdr = 0) ∧
  (r.conn.sending = false → (Spec.split (Spec.writes t)).input = .idle ∧
    Spec.hasQuitFrame (Spec.writes t) = decide (r.conn.next = requests)) ∧
  (r.conn.next = requests → Spec.hasQuitFrame (Spec.writes t) = true) ∧
  Spec.NoBytesAfterQuit (Spec.writes t) ∧
  (r.closed = true → r.conn.next = requests ∨
    ⟨.toClient, .eof⟩ ∈ Trace.Monitor.view kvPort .client t) ∧
  ClientEnds t

/-- The trace invariant `ClientEndsOk` holds across `clientInit` and `clientStep`. -/
public theorem kvClient_ends_traces : Effect.ReactorTraces ⟨clientInit.Pre, clientInit.Post⟩
    ⟨clientStep.Pre, clientStep.Post⟩ kvClient.Assumed ClientEndsOk where
  establishes _ _ r' t _ assumed post := by
    obtain ⟨hwf, hprot, hwr, hcl, hnext, heof⟩ := post
    have hass := assumed_reads assumed
    have hpc := Trace.Monitor.Conforms.init (hprot hass)
    have hwf_all := heof hass
    refine ⟨hpc, hwf, by simp [hnext, requests], fun hs => ?_,
      fun _ hge => by simp [hnext, requests] at hge,
      fun _ => by simp [hwr, hnext, requests, Spec.split, Spec.hasQuitFrame, Spec.hasQuitFrom],
      fun hreq => by simp [hnext, requests] at hreq,
      Spec.noBytesAfterQuit_of_false (by simp [hwr, Spec.hasQuitFrame, Spec.hasQuitFrom]),
      fun hc => .inr ((hwf_all.1 hc).2),
      ⟨hpc.accepts,
        Spec.noBytesAfterQuit_of_false (by simp [hwr, Spec.hasQuitFrame, Spec.hasQuitFrom]),
        fun pre rest hv => by
          have : ⟨.toServer, .close⟩ ∈ Trace.Monitor.view kvPort .client t := by
            rw [hv]; simp
          exact absurd this hcl⟩⟩
    · exfalso
      cases hrc : r'.closed
      · simp [(hwf_all.2 hrc).1] at hs
      · simp [(hwf_all.1 hrc).1] at hs
  preserves _ r r' t step inv _ assumed post := by
    obtain ⟨hpc, hwf, hnext_le, hsnd_lt, hsnd_ge, hnsnd, hreq, hnb, hcl, hce⟩ := inv
    obtain ⟨hwf', hprot', hstep⟩ := post
    have hass := assumed_reads assumed
    have hpc_next := hpc.step (hprot' hass)
    obtain ⟨hwr, hclose_step, h_act⟩ := hstep
    obtain ⟨h_closed_step, h_quit_step, hcl_imp, hsnd_put, hnsnd_recv⟩ := h_act hass
    have hce_of_close :
        (⟨.toServer, .close⟩ ∈ Trace.Monitor.view kvPort .client step →
          Spec.hasQuitFrame (Spec.writes (t ++ step)) = true ∨
          ⟨.toClient, .eof⟩ ∈ Trace.Monitor.view kvPort .client t) →
        Spec.NoBytesAfterQuit (Spec.writes (t ++ step)) →
        ClientEnds (t ++ step) := by
      intro hcl_s hnb'
      refine ⟨hpc_next.accepts, hnb', fun pre rest hv => ?_⟩
      rw [Spec.view_append] at hv
      rcases append_split_elem hv with ⟨r1, hpt⟩ | ⟨p1, rfl, hmem⟩
      · rcases hce.2.2 pre r1 hpt with heof | hqt
        · exact .inl heof
        · exact .inr
            (Spec.hasQuitFrame_prefix ⟨Spec.writes step, (Spec.writes_append t step).symm⟩ hqt)
      · rcases hcl_s hmem with hqt | heof
        · exact .inr hqt
        · exact .inl (List.mem_append_left p1 heof)
    have no_write_preserve : Spec.writes step = [] →
        r'.conn.next = r.conn.next →
        (r'.conn.sending = r.conn.sending ∧ r'.conn.out = r.conn.out ∧
          r'.conn.tx = r.conn.tx ∧ r'.conn.txPos = r.conn.txPos) →
        (r'.closed = true → r'.conn.next = requests ∨
          ⟨.toClient, .eof⟩ ∈ Trace.Monitor.view kvPort .client (t ++ step)) →
        ClientEnds (t ++ step) →
        ClientEndsOk r' (t ++ step) := by
      intro hws hnx hsame hcr hce'
      have hweq : Spec.writes (t ++ step) = Spec.writes t := by simp [Spec.writes_append, hws]
      refine ⟨hpc_next, hwf', hnx ▸ hnext_le, ?_, ?_, ?_, ?_, hweq ▸ hnb, hcr, hce'⟩
      · intro hs hlt
        obtain ⟨hb, htp, hhdr, hhi, hlf, prev, hp_eq, hp_q, hp_i⟩ :=
          hsnd_lt (hsame.1 ▸ hs) (hnx ▸ hlt)
        exact ⟨hnx ▸ hsame.2.2.1 ▸ hb, hnx ▸ hsame.2.2.2 ▸ htp,
          by rw [hsame.2.1, hsame.2.2.2]; exact hhdr,
          fun hp1 => by rw [hsame.2.1]; exact hhi (hsame.2.2.2 ▸ hp1),
          fun hp2 => by rw [hsame.2.1, hnx, hsame.2.2.2]; exact hlf (hsame.2.2.2 ▸ hp2),
          prev, by rw [hweq, ← hp_eq, hnx, hsame.2.2.2], hp_q, hp_i⟩
      · intro hs hge
        rw [hsame.2.1]
        exact hsnd_ge (hsame.1 ▸ hs) (hnx ▸ hge)
      · intro hns
        simpa [hweq, hnx] using hnsnd (hsame.1 ▸ hns)
      · intro hnr
        exact hweq ▸ hreq (hnx ▸ hnr)
    by_cases hrc : r.closed = true
    · obtain ⟨hrc', hcon'⟩ := h_closed_step hrc
      have hws : Spec.writes step = [] := by simp [hwr, hrc]
      have hweq : Spec.writes (t ++ step) = Spec.writes t := by simp [Spec.writes_append, hws]
      apply no_write_preserve hws (by rw [hcon']) (by simp [hcon'])
      · intro _
        rcases hcl hrc with heq | heof
        · exact .inl (hcon' ▸ heq)
        · exact .inr (Spec.view_append .. ▸ List.mem_append_left _ heof)
      · refine hce_of_close (fun _ => ?_) (hweq ▸ hnb)
        rcases hcl hrc with heq | heof
        · exact .inl (hweq ▸ hreq heq)
        · exact .inr heof
    · have hrcf : r.closed = false := Bool.eq_false_iff.mpr hrc
      by_cases hsnd : r.conn.sending = true
      · by_cases hquit : r.conn.out.hdr = 0 ∧ requests ≤ r.conn.next
        · obtain ⟨hrc', hcon'⟩ := h_quit_step hrcf hsnd hquit.1 hquit.2
          have hws : Spec.writes step = [] := by simp [hwr, hrcf, hsnd, hquit]
          have hweq : Spec.writes (t ++ step) = Spec.writes t := by simp [Spec.writes_append, hws]
          have hneq : r.conn.next = requests :=
            UInt8.toNat_inj.mp (Nat.le_antisymm hnext_le (UInt8.le_iff_toNat_le.mp hquit.2))
          apply no_write_preserve hws (by rw [hcon']) (by simp [hcon'])
          · intro _; exact .inl (hcon' ▸ hneq)
          · exact hce_of_close (fun _ => .inl (hweq ▸ hreq hneq)) (hweq ▸ hnb)
        · have hlt : r.conn.next.toNat < requests.toNat := by
            apply Nat.lt_of_not_ge
            intro hge
            have hge' : requests ≤ r.conn.next := UInt8.le_iff_toNat_le.mpr hge
            exact hquit ⟨hsnd_ge hsnd hge, hge'⟩
          obtain ⟨hb, htp, hhdr, hhi, hlf, prev, hp_eq, hp_q, hp_i⟩ := hsnd_lt hsnd hlt
          have htp_buf : r.conn.txPos < bufLen :=
            Nat.lt_of_lt_of_le htp (Nat.le_trans (reqBytes_len_le r.conn.next) (by decide))
          have hb_eq : r.conn.tx[r.conn.txPos]'htp_buf = (reqBytes r.conn.next)[r.conn.txPos]'htp :=
            reqBytes_get_of_ReqBuf hb r.conn.txPos htp
          obtain ⟨hrc', hsent⟩ := hsnd_put hrcf hsnd hquit
          simp only [htp_buf, ↓reduceDIte] at hsent
          have hws : Spec.writes step = [(r.conn.tx[r.conn.txPos]'htp_buf).toNat] := by
            simp [hwr, hrcf, hsnd, hquit, htp_buf]
          have hnc : ⟨.toServer, .close⟩ ∉ Trace.Monitor.view kvPort .client step := by
            intro hmem
            rcases hclose_step hmem with h1 | h2
            · exact hrc h1
            · exact hquit ⟨h2.2.1, h2.2.2⟩
          have hwr_eq : Spec.writes (t ++ step) =
              prev ++ ((reqBytes r.conn.next).take (r.conn.txPos + 1)).map UInt8.toNat := by
            rw [Spec.writes_append, hws, ← hp_eq, List.append_assoc, hb_eq, List.take_add_one,
              List.getElem?_eq_getElem htp, Option.toList_some, List.map_append, List.map_singleton]
          have hq_t : Spec.hasQuitFrame (Spec.writes t) = false := by
            rw [← hp_eq, Spec.hasQuitFrame_append, hp_q, Bool.false_or, hp_i]
            exact hasQuitFrom_idle_of_take (by simp [requests] at hlt; omega) r.conn.txPos htp
          have hnb' : Spec.NoBytesAfterQuit (Spec.writes (t ++ step)) := by
            rw [Spec.writes_append, hws]
            exact Spec.noBytesAfterQuit_append_single hq_t
          have hce' : ClientEnds (t ++ step) := hce_of_close (fun h => absurd h hnc) hnb'
          rcases hsent with ⟨htx', htp', h0, h1, h2⟩
          simp only [htp_buf, ↓reduceIte] at htp'
          by_cases hp0 : r.conn.txPos = 0
          · rw [hp0] at hhdr htp' hwr_eq
            obtain ⟨hs', hn', hh', hhi'⟩ := h0 hhdr
            have hnext_lt : r'.conn.next.toNat < requests.toNat := by rw [hn']; exact hlt
            have h1lt : 1 < (reqBytes r'.conn.next).length := by
              rw [hn']; exact Nat.lt_of_lt_of_le (by decide) (reqBytes_len_ge _)
            have htx0 : (r.conn.tx[r.conn.txPos]'htp_buf).toNat = 0 := by
              rw [hb_eq]; simp only [hp0, reqBytes_byte0]
            refine ⟨hpc_next, hwf', by omega, fun _ _ => ⟨hn' ▸ htx' ▸ hb, by omega,
              by simp [htp', hh'],
              fun _ => by rw [hhi', htx0],
              fun hge2 => by omega,
              prev, by simpa [hn', htp'] using hwr_eq.symm, hp_q, hp_i⟩,
              fun _ hge => by omega, fun hns => absurd hs' (by simp [hns]),
              fun hnr => absurd (by rw [hnr] at hnext_lt; exact hnext_lt) (Nat.lt_irrefl _),
              hnb', fun hcr => absurd hcr (by simp [hrc']), hce'⟩
          · by_cases hp1 : r.conn.txPos = 1
            · rw [hp1] at hhdr htp' hwr_eq
              simp only [Nat.one_ne_zero, ↓reduceIte] at hhdr
              have hb1 : ((reqBytes r.conn.next)[1]'(by omega)).toNat =
                  (reqBytes r.conn.next).length - 2 := by
                simp only [reqBytes]
                split <;> first | rfl | (split <;> rfl)
              have hb1' : ((reqBytes r.conn.next)[r.conn.txPos]'htp).toNat =
                  (reqBytes r.conn.next).length - 2 := by
                simpa [hp1] using hb1
              have hne0 : (r.conn.out.hi * 256 + (r.conn.tx[r.conn.txPos]'htp_buf).toNat) ≠ 0 := by
                rw [hhi hp1, Nat.zero_mul, Nat.zero_add, hb_eq, hb1']
                have := reqBytes_len_ge r.conn.next; omega
              obtain ⟨hs', hn', hh', hlf'⟩ := (h1 hhdr).2 hne0
              have h2lt : 2 < (reqBytes r'.conn.next).length := by
                rw [hn']; exact Nat.lt_of_lt_of_le (by decide) (reqBytes_len_ge _)
              refine ⟨hpc_next, hwf', by rw [hn']; exact hnext_le,
                fun _ _ => ⟨hn' ▸ htx' ▸ hb, by omega, by simp [htp', hh'],
                  fun h1' => by omega,
                  fun _ => by
                    rw [htp', hlf', hhi hp1, Nat.zero_mul, Nat.zero_add, hb_eq, hb1', hn'],
                  prev, by simpa [hn', htp'] using hwr_eq.symm, hp_q, hp_i⟩,
                fun _ hge => by rw [hn'] at hge; omega,
                fun hns => absurd hs' (by simp [hns]),
                fun hnr => by rw [hn', ← UInt8.toNat_inj] at hnr; omega, hnb',
                fun hcr => absurd hcr (by simp [hrc']), hce'⟩
            · have hp2 : 2 ≤ r.conn.txPos := by omega
              simp only [show r.conn.txPos ≠ 0 by omega, ↓reduceIte, hp1] at hhdr
              have hleft := hlf hp2
              by_cases hlast : r.conn.txPos + 1 < (reqBytes r.conn.next).length
              · obtain ⟨hs', hn', hh', hlf'⟩ := (h2 hhdr).2 (by omega)
                refine ⟨hpc_next, hwf', by rw [hn']; exact hnext_le,
                  fun _ _ => ⟨hn' ▸ htx' ▸ hb, by rw [htp', hn']; exact hlast,
                    by simp [hh', show r'.conn.txPos ≠ 0 by omega, show r'.conn.txPos ≠ 1 by omega],
                    fun _ => by omega,
                    fun _ => by rw [htp', hlf', hleft, hn']; omega,
                    prev, by simpa [hn', htp'] using hwr_eq.symm, hp_q, hp_i⟩,
                  fun _ hge => by rw [hn'] at hge; omega,
                  fun hns => absurd hs' (by simp [hns]),
                  fun hnr => by rw [hn', ← UInt8.toNat_inj] at hnr; omega, hnb',
                  fun hcr => absurd hcr (by simp [hrc']), hce'⟩
              · have htx_end : r.conn.txPos + 1 = (reqBytes r.conn.next).length := by omega
                obtain ⟨hs', hn'⟩ := (h2 hhdr).1 (by omega)
                have hn_eq : r'.conn.next.toNat = r.conn.next.toNat + 1 := by
                  rw [hn', UInt8.toNat_add, UInt8.toNat_one]
                  have : requests.toNat = 11 := rfl
                  exact Nat.mod_eq_of_lt (by omega)
                have hfull_eq : Spec.writes (t ++ step) =
                    prev ++ ((reqBytes r.conn.next).map UInt8.toNat) := by
                  rw [hwr_eq, htx_end, List.take_length]
                have hsr :=
                  split_reqBytes_full (by simp [requests] at hlt; omega : r.conn.next.toNat ≤ 10)
                have hsplit_eq : (Spec.split (Spec.writes (t ++ step))).input = .idle := by
                  rw [hfull_eq, Spec.split, List.foldl_append, split_feed_bytes]
                  have : (Spec.split prev).input = .idle := hp_i
                  simp only [Spec.split] at this hsr
                  rw [this]
                  exact hsr.1
                have hq_next : Spec.hasQuitFrame (Spec.writes (t ++ step)) =
                    decide (r'.conn.next = requests) := by
                  rw [hfull_eq, Spec.hasQuitFrame_append, hp_q, Bool.false_or, hp_i, hsr.2]
                  have hreq_eq : (r'.conn.next = requests) ↔ r.conn.next.toNat = 10 := by
                    rw [← UInt8.toNat_inj]
                    have : requests.toNat = 11 := rfl
                    omega
                  by_cases h10 : r.conn.next.toNat = 10 <;> simp [h10, hreq_eq]
                refine ⟨hpc_next, hwf', by have : requests.toNat = 11 := rfl; omega,
                  fun hs => absurd hs (by simp [hs']),
                  fun hs => absurd hs (by simp [hs']),
                  fun _ => ⟨hsplit_eq, hq_next⟩,
                  fun hnr => by simpa [hnr] using hq_next,
                  hnb', fun hcr => absurd hcr (by simp [hrc']), hce'⟩
      · have hnsf : r.conn.sending = false := Bool.eq_false_iff.mpr hsnd
        have hws : Spec.writes step = [] := by simp [hwr, hrcf, hnsf]
        have hweq : Spec.writes (t ++ step) = Spec.writes t := by simp [Spec.writes_append, hws]
        have hnc : ⟨.toServer, .close⟩ ∉ Trace.Monitor.view kvPort .client step := by
          intro hmem
          rcases hclose_step hmem with h1 | h2
          · exact hrc h1
          · exact hsnd h2.1
        have hce' : ClientEnds (t ++ step) := hce_of_close (fun h => absurd h hnc) (hweq ▸ hnb)
        by_cases hrc' : r'.closed = true
        · rcases hcl_imp hrc' with h1 | h2 | ⟨heof, hn', hs', ho', htx', htp'⟩
          · exact absurd h1 hrc
          · exact absurd h2.1 hsnd
          · apply no_write_preserve hws hn' ⟨hs', ho', htx', htp'⟩
            · intro _; exact .inr (Spec.view_append .. ▸ List.mem_append_right _ heof)
            · exact hce'
        · have hrcf' : r'.closed = false := Bool.eq_false_iff.mpr hrc'
          obtain ⟨hn', hs_t, hs_f⟩ := hnsnd_recv hrcf hnsf hrcf'
          by_cases hsnd' : r'.conn.sending = true
          · obtain ⟨hb', htp', hhdr'⟩ := hs_t hsnd'
            obtain ⟨hsp_t, hq_t⟩ := hnsnd hnsf
            refine ⟨hpc_next, hwf', hn' ▸ hnext_le,
              fun _ hlt' => ⟨hb',
                by rw [htp']
                   exact Nat.lt_of_lt_of_le (by decide) (reqBytes_len_ge _),
                by simp [htp', hhdr'], fun h1 => by omega, fun h2 => by omega,
                Spec.writes t, by simp [hweq, htp'], by
                  have : r.conn.next ≠ requests := fun h => by
                    rw [hn', h] at hlt'; simp [requests] at hlt'
                  simpa [this] using hq_t, hsp_t⟩,
              fun _ _ => hhdr',
              fun hns => absurd hsnd' (by simp [hns]),
              fun hnr => hweq ▸ hreq (hn' ▸ hnr),
              hweq ▸ hnb, fun hc => absurd hc hrc', hce'⟩
          · have hnsf' : r'.conn.sending = false := Bool.eq_false_iff.mpr hsnd'
            obtain ⟨htx', htp', ho'⟩ := hs_f hnsf'
            exact no_write_preserve hws hn' ⟨hnsf'.trans hnsf.symm, ho', htx', htp'⟩
              (fun hc => absurd hc hrc') hce'
  enables _ _ inv := inv.2.1

open Link Sim in
/-- Where the headline theorem holds of `kvClient`, every prefix of the compiled client's trace ends
cleanly: it writes no bytes after its quit request and closes only after reading end-of-input or
completing its quit request. -/
public theorem kvClient_ends {toolchain : Toolchain} {meaning : Oracle → Core.Env}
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
    ∀ trace, machine.PrefixTraces start trace → ClientEnds trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor kvClient_ends_traces
      ⟨clientEnds_prefixClosed, ⟨clientProtocol.accepts_prefixClosed [] [] ⟨[], rfl⟩
        ⟨clientProtocol.start, rfl⟩, Spec.noBytesAfterQuit_of_false rfl,
        fun _ _ h => by simp [Trace.Monitor.view] at h⟩,
        fun _ _ h => h.2.2.2.2.2.2.2.2.2⟩ contracts)
    meets starts

end Millipede.Examples.Kv.Client

mp unit
