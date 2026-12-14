module

public import Millipede.Examples.KvStore
public import Millipede.Lib.Mono
public import Millipede.Link.Traces

/-!
# A key-value server that conforms to its protocol

`kv` serves the protocol of `KvProto` over standard input and output, with the store of `KvStore`.
Its `init` sets the configuration, empties the store and owes the client a greeting, a response
frame of identifier 0 whose value is `kv1`, and writes its first byte. Each step then performs one
action, one byte of I/O: it writes the next byte of a response while one is pending, and otherwise
reads the next byte of a request. A request whose bytes span several steps is assembled across them
in the root, and the read of a request's last byte serves it and writes its response into the
root's output buffer. The end of input closes the server, and so does the response to a request to
quit, after which the next action exits.

The root's configuration is frozen after `init`, and a monotone counter counts the requests served,
which a request for statistics reports. The step `act` says in its contract that the protocol's
monitor moves from the root's phase before the action to its phase after it, so the monitor's state
is a function of the root, `phaseOf`, and costs nothing at run time. Its budget is two events of
standard I/O and two of the process, the sum of its branches. The program's trace invariant is
conformance to the monitor, the root's well-formedness `Server.Wf` and the frozen configuration.

A step performs one action and not several, because the root holds a guarded field: a function
that lends the root to `act` must prove that it keeps the guard, and that proof reads the `keeps`
of `act` and not its contract, so the second call cannot be given the precondition `Server.Wf`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Kv

open Millipede Millipede.Lib Millipede.Examples.Lru Millipede.Examples.Wire

/-- The bytes of the connection: the request being read and the response being written. This is
data with ghost fields, the bounds of the counts. -/
public structure Io where
  /-- how many bytes of the request's length are read: 0, 1, or 2 while its body is read -/
  hdr : usize
  /-- the first byte of the request's length -/
  lenHi : usize
  /-- the bytes of the request's body still to read -/
  left : usize
  /-- the length of the request's body -/
  flen : usize
  /-- the bytes of the body kept in `rx`, at most 64 -/
  got : usize
  /-- the start of the request's body -/
  rx : Arr UInt8 64
  /-- the response -/
  tx : Arr UInt8 64
  /-- the length of the response -/
  txLen : usize
  /-- the bytes of the response written -/
  txPos : usize
  /-- the count of the length's bytes -/
  hdrOk : hdr ≤ 2
  /-- a byte -/
  lenHiOk : lenHi < 256
  /-- a length of 16 bits -/
  leftOk : left < 65536
  /-- a length of 16 bits -/
  flenOk : flen < 65536
  /-- `rx` holds what is kept -/
  gotOk : got ≤ 64
  /-- what is written of the response is part of it -/
  posOk : txPos ≤ txLen
  /-- the response fits `tx` -/
  lenOk : txLen ≤ 64
  deriving Data

/-- The server's state of one connection: its bytes, the request read, the reply and the store.
This is data. -/
public structure Engine where
  /-- the bytes of the connection -/
  io : Io
  /-- the request being served -/
  req : Request
  /-- the store's reply to it -/
  rep : Reply
  /-- the store -/
  store : Store
  deriving Data

/-- The root of the server. This is data. -/
public structure Server where
  /-- the configuration, frozen after `init` -/
  cfg : Config
  /-- the requests served, which only rises -/
  served : Mono
  /-- whether the server has exited -/
  closed : Bool
  /-- whether the client asked the server to quit -/
  quit : Bool
  /-- the connection and the store -/
  eng : Engine
  deriving Data

mp guard Server frozen [cfg]

/-- The configuration `init` sets. -/
@[expose] public def cfg0 : Config := ⟨16, 32⟩

/-- The response pending is a frame: its first two bytes give the length of the rest. -/
@[expose] public def Io.Framed (io : Io) : Prop :=
  2 ≤ io.txLen ∧ (io.tx[0]'idx0).toNat * 256 + (io.tx[1]'idx1).toNat + 2 = io.txLen

/-- The connection's bytes are well formed: the counts of the request's length and body agree
with the protocol, and a response is pending only between requests, as a frame. -/
@[expose] public def Io.Wf (io : Io) : Prop :=
  (io.hdr = 2 → 1 ≤ io.left) ∧ (io.txPos < io.txLen → io.hdr = 0 ∧ io.Framed)

/-- Where the connection is in the protocol. -/
@[expose] public def Io.phase (io : Io) : Phase :=
  if io.txPos < io.txLen then
    if io.txPos = 0 then .owed
    else if io.txPos = 1 then .outHi (io.tx[0]'idx0).toNat
    else .outBody (io.txLen - io.txPos)
  else if io.hdr = 0 then .idle
  else if io.hdr = 1 then .lenHi io.lenHi
  else .body io.left

/-- Where the server is in the protocol, read from the root. -/
@[expose] public def phaseOf (r : Server) : Phase := if r.closed then .closed else r.eng.io.phase

/-- The root is well formed: the store's cache meets its invariant, the configuration's limits fit
the buffers, the connection's bytes are well formed, and a request to quit comes between
requests. -/
@[expose] public def Server.Wf (r : Server) : Prop :=
  r.eng.store.cache.Inv ∧ r.cfg.maxKey.toNat ≤ 16 ∧ r.cfg.maxVal.toNat ≤ 32 ∧ r.eng.io.Wf ∧
    (r.quit = true → r.eng.io.hdr = 0)

-- read the byte `c` of a request, and say whether it is the request's last: the first byte of the
-- length, the second, which starts the body or ends an empty request, or a byte of the body, which
-- is kept while `rx` has room
mp def feed (io : &mut Io) (c : UInt8) requires io.hdr = 2 → 1 ≤ io.left
    ensures io'.txLen = io.txLen ∧ io'.txPos = io.txPos ∧ io'.tx = io.tx ∧
      (io'.hdr = 2 → 1 ≤ io'.left) ∧ (result = true → io'.hdr = 0) ∧
      (io.hdr = 0 → result = false ∧ io'.hdr = 1 ∧ io'.lenHi = c) ∧
      (io.hdr = 1 → (io.lenHi * 256 + c = 0 → result = true) ∧
        (io.lenHi * 256 + c ≠ 0 → result = false ∧ io'.hdr = 2 ∧ io'.left = io.lenHi * 256 + c)) ∧
      (io.hdr = 2 → (io.left ≤ 1 → result = true) ∧
        (1 < io.left → result = false ∧ io'.hdr = 2 ∧ io'.left = io.left - 1)) : Bool := do
  let b := c.toUsize
  if io.hdr == 0 then
    io.lenHi := b
    io.hdr := 1
    return false
  if io.hdr == 1 then
    let len := io.lenHi * 256 + b
    io.flen := len
    io.got := 0
    if len == 0 then
      io.hdr := 0
      return true
    io.left := len
    io.hdr := 2
    return false
  -- a byte past the room of `rx` is read and dropped; the branches end alike, rather than joining
  if io.got < 64 then
    io.rx[io.got] := c
    io.got := io.got + 1
    io.left := io.left - 1
    if io.left == 0 then
      io.hdr := 0
      return true
    return false
  io.left := io.left - 1
  if io.left == 0 then
    io.hdr := 0
    return true
  return false

-- parse the first `n` bytes of `rx` as a request
mp def parseFrame (rx : &Arr UInt8 64) (n : usize) (q : &mut Request) requires n ≤ 64 : UInt8 :=
  parse (&rx[0...<n]) (&mut q)

-- serve the request whose body `e.io` has read, with the statistic `served`, and write its
-- response; say whether the request asks the server to quit
set_option mp.autoProve false in
mp def serve (e : &mut Engine) (cfg : &Config) (served : UInt64)
    requires e.store.cache.Inv ∧ cfg.maxKey.toNat ≤ 16 ∧ cfg.maxVal.toNat ≤ 32
    ensures e'.store.cache.Inv ∧ e'.io.txPos = 0 ∧ e'.io.Framed ∧ e'.io.hdr = e.io.hdr ∧
      e'.io.lenHi = e.io.lenHi : Bool := do
  e.io.txPos := 0
  if e.io.flen > 64 then
    let n := respond (&mut e.io.tx) statusTooLarge 0 (&e.rep.val) 0
    e.io.txLen := n
    return false
  let st := parseFrame (&e.io.rx) e.io.got (&mut e.req)
  if st != statusOk then
    let n := respond (&mut e.io.tx) st e.req.id (&e.rep.val) 0
    e.io.txLen := n
    return false
  match handle (&mut e.store) (&e.req) (&cfg) served (&mut e.rep) with
  | ok _ =>
    let n := respond (&mut e.io.tx) e.rep.status e.req.id (&e.rep.val) e.rep.vlen
    e.io.txLen := n
    return e.req.op == 5
  | err s =>
    let n := respond (&mut e.io.tx) s e.req.id (&e.rep.val) 0
    e.io.txLen := n
    return false

mp prove serve by
  intro e cfg served
  vcgen [serve, serve.Pre, serve.Post]
  all_goals simp only [serve.Pre, serve.Post, respond.Pre, respond.Post, parseFrame.Pre,
    handle.Pre, handle.Post, Io.Framed] at *
  all_goals first | contradiction | grind [Request.idOk, Reply.vlenOk, Io.gotOk, Io.lenOk]

/-- The monitor's run on one event is its step. -/
theorem protocol_run_one (p : Phase) (e : Event) : protocol.run p [e] = protocol.step p e := by
  simp only [Trace.Monitor.run_cons, Trace.Monitor.run_nil]
  cases protocol.step p e <;> rfl

/-- Between responses, the connection's phase is that of the request being read. -/
theorem Io.phase_reading {io : Io} (side : io.txLen ≤ io.txPos) :
    io.phase = if io.hdr = 0 then .idle else if io.hdr = 1 then .lenHi io.lenHi else .body io.left :=
  by simp [Io.phase, Nat.not_lt.mpr side]

/-- A connection with a response at its start owes it. -/
theorem phaseOf_owed {r : Server} (open_ : r.closed = false) (start : r.eng.io.txPos = 0)
    (framed : r.eng.io.Framed) : phaseOf r = .owed := by
  obtain ⟨two, -⟩ := framed
  have ne : r.eng.io.txLen ≠ 0 := by dsimp only [usize] at *; omega
  simp [phaseOf, Io.phase, open_, start, ne]

/-- An exit between frames or after the close closes the server. -/
theorem moves_exit {r r' : Server} {e : Event} (name : e.call.name = .syscall 60)
    (between : r.closed = true ∨ (r.eng.io.hdr = 0 ∧ r.eng.io.txLen ≤ r.eng.io.txPos))
    (closed : r'.closed = true) : protocol.run (phaseOf r) [e] = some (phaseOf r') := by
  rw [protocol_run_one]
  rcases between with c | ⟨h, side⟩
  · simp [protocol, phaseOf, name, c, closed, Phase.exits]
  · by_cases c : r.closed = true
    · simp [protocol, phaseOf, name, c, closed, Phase.exits]
    · simp [protocol, phaseOf, name, c, closed, Io.phase_reading side, h, Phase.exits]

/-- The end of input closes the server. -/
theorem moves_end {r r' : Server} {e : Event} (open_ : r.closed = false)
    (side : r.eng.io.txLen ≤ r.eng.io.txPos) (name : e.call.name = readName)
    (ended : e.answer.result % 2 ^ 64 = 256) (closed : r'.closed = true) :
    protocol.run (phaseOf r) [e] = some (phaseOf r') := by
  rw [protocol_run_one]
  by_cases h0 : r.eng.io.hdr = 0 <;> by_cases h1 : r.eng.io.hdr = 1 <;>
    simp [protocol, phaseOf, open_, closed, name, Io.phase_reading side, h0, h1, Phase.read, ended]

/-- Writing the next byte of a pending response moves the monitor along the response. -/
theorem moves_put {r r' : Server} {e : Event} (wf : r.eng.io.Wf) (open_ : r.closed = false)
    (pending : r.eng.io.txPos < r.eng.io.txLen) (fits : r.eng.io.txPos < 64)
    (name : e.call.name = putName)
    (args : e.call.args = [(r.eng.io.tx[r.eng.io.txPos]'fits).toNat])
    (open' : r'.closed = false) (pos : r'.eng.io.txPos = r.eng.io.txPos + 1)
    (len : r'.eng.io.txLen = r.eng.io.txLen) (tx : r'.eng.io.tx = r.eng.io.tx)
    (hdr : r'.eng.io.hdr = r.eng.io.hdr) : protocol.run (phaseOf r) [e] = some (phaseOf r') := by
  obtain ⟨-, between⟩ := wf
  obtain ⟨h0, two, framed⟩ := between pending
  have := (r.eng.io.tx[r.eng.io.txPos]'fits).toNat_lt
  rw [protocol_run_one]
  have b0 := (r.eng.io.tx[0]'idx0).toNat_lt
  have b1 := (r.eng.io.tx[1]'idx1).toNat_lt
  have bp := (r.eng.io.tx[r.eng.io.txPos]'fits).toNat_lt
  by_cases p0 : r.eng.io.txPos = 0
  · have l0 : 0 < r.eng.io.txLen := by dsimp only [usize] at *; omega
    have l1 : 1 < r.eng.io.txLen := by dsimp only [usize] at *; omega
    simp [protocol, phaseOf, open_, open', name, args, Io.phase, pos, len, tx, p0,
      Phase.write, l0, l1]
    omega
  by_cases p1 : r.eng.io.txPos = 1
  · have l1 : 1 < r.eng.io.txLen := by dsimp only [usize] at *; omega
    have hb : (r.eng.io.tx[1]'idx1).toNat < 256 := b1
    by_cases e2 : 2 < r.eng.io.txLen
    · have hz : ¬((r.eng.io.tx[0]'idx0).toNat * 256 = 0 ∧ (r.eng.io.tx[1]'idx1).toNat = 0) := by
        dsimp only [usize] at *; omega
      have heq : (r.eng.io.tx[0]'idx0).toNat * 256 + (r.eng.io.tx[1]'idx1).toNat =
          r.eng.io.txLen - 2 := Nat.eq_sub_of_add_eq framed
      simp [protocol, phaseOf, open_, open', name, args, Io.phase, pos, len, p1, Phase.write, l1,
        e2, hb]
      simp only [hz, heq, ite_false]
    · have hz : (r.eng.io.tx[0]'idx0).toNat * 256 = 0 ∧ (r.eng.io.tx[1]'idx1).toNat = 0 := by
        dsimp only [usize] at *; omega
      simp [protocol, phaseOf, open_, open', name, args, Io.phase, pos, len, hdr, p1, h0,
        Phase.write, l1, e2, hz]
  · have hb : (r.eng.io.tx[r.eng.io.txPos]'fits).toNat < 256 := bp
    by_cases hl : r.eng.io.txPos + 1 < r.eng.io.txLen
    · have hn : ¬r.eng.io.txLen ≤ 1 + r.eng.io.txPos := by dsimp only [usize] at *; omega
      simp [protocol, phaseOf, open_, open', name, args, Io.phase, pos, len, p0, p1,
        Phase.write, pending, hl, hn, hb]
      dsimp only [usize] at *; omega
    · have hn : r.eng.io.txLen ≤ 1 + r.eng.io.txPos := by dsimp only [usize] at *; omega
      simp [protocol, phaseOf, open_, open', name, args, Io.phase, pos, len, h0, hdr, p0, p1,
        Phase.write, pending, hl, hn, hb]

/-- Reading a byte of a request that is not its last moves the monitor along the request. -/
theorem moves_read {r r' : Server} {e : Event} {b : UInt8} {io' : Io} (open_ : r.closed = false)
    (side : r.eng.io.txLen ≤ r.eng.io.txPos) (name : e.call.name = readName)
    (byte : b.toNat = e.answer.result % 2 ^ 64) (fed : feed.Post r.eng.io b false io')
    (open' : r'.closed = false) (io : r'.eng.io = io') :
    protocol.run (phaseOf r) [e] = some (phaseOf r') := by
  obtain ⟨len, pos, -, -, -, h0, h1, h2⟩ := fed
  have hb := b.toNat_lt
  have hdr := r.eng.io.hdrOk
  have side' : io'.txLen ≤ io'.txPos := by rw [len, pos]; exact side
  rw [protocol_run_one]
  simp only [protocol, phaseOf, open_, open', name, io, Io.phase_reading side,
    Io.phase_reading side', ite_true, Bool.false_eq_true, ite_false]
  rw [← byte]
  have hb' : b.toNat < 256 := hb
  by_cases c0 : r.eng.io.hdr = 0
  · obtain ⟨-, d1, d2⟩ := h0 c0
    simp [c0, d1, d2, Phase.read, hb']
  by_cases c1 : r.eng.io.hdr = 1
  · by_cases z : r.eng.io.lenHi * 256 + b.toNat = 0
    · exact absurd ((h1 c1).1 z) (by simp)
    · obtain ⟨-, d1, d2⟩ := (h1 c1).2 z
      simp [c1, d1, d2, Phase.read, hb']
      dsimp only [usize] at *; omega
  · have c2 : r.eng.io.hdr = 2 := by dsimp only [usize] at *; omega
    by_cases z : r.eng.io.left ≤ 1
    · exact absurd ((h2 c2).1 z) (by simp)
    · obtain ⟨-, d1, d2⟩ := (h2 c2).2 (by dsimp only [usize] at *; omega)
      simp [c0, c1, d1, d2, Phase.read, hb', z]

/-- Reading the last byte of a request moves the monitor to the response it owes. -/
theorem moves_last {r : Server} {e : Event} {b : UInt8} {io' : Io} (open_ : r.closed = false)
    (side : r.eng.io.txLen ≤ r.eng.io.txPos) (name : e.call.name = readName)
    (byte : b.toNat = e.answer.result % 2 ^ 64) (fed : feed.Post r.eng.io b true io') :
    protocol.run (phaseOf r) [e] = some .owed := by
  obtain ⟨-, -, -, -, -, h0, h1, h2⟩ := fed
  have hb : b.toNat < 256 := b.toNat_lt
  have hdr := r.eng.io.hdrOk
  rw [protocol_run_one]
  simp only [protocol, phaseOf, open_, name, Io.phase_reading side, ite_true, Bool.false_eq_true,
    ite_false]
  rw [← byte]
  by_cases c0 : r.eng.io.hdr = 0
  · exact absurd (h0 c0).1 (by simp)
  by_cases c1 : r.eng.io.hdr = 1
  · by_cases z : r.eng.io.lenHi * 256 + b.toNat = 0
    · simp [c1, Phase.read, hb, z]
    · exact absurd ((h1 c1).2 z).1 (by simp)
  · have c2 : r.eng.io.hdr = 2 := by dsimp only [usize] at *; omega
    by_cases z : r.eng.io.left ≤ 1
    · simp [c0, c1, Phase.read, hb, z]
    · exact absurd ((h2 c2).2 (by dsimp only [usize] at *; omega)).1 (by simp)

-- perform one action: exit after a close, write the next byte of a pending response, exit after a
-- request to quit, or read the next byte of a request, serving it when it is the last
set_option mp.autoProve false in
mp def act (r : &mut Server) (io : &Cap "stdio") (proc : &Cap "proc") effects [stdio, proc]
    events [stdio ≤ 2, proc ≤ 2] requires r.Wf
    ensures r'.Wf ∧ r'.cfg = r.cfg ∧
      (Trace.Always readByte.Assumption events → protocol.run (phaseOf r) events = some (phaseOf r')) :
    Unit := do
  if r.closed then
    let _ := exit 0
    return
  if r.eng.io.txPos < r.eng.io.txLen then
    let _ := putByte r.eng.io.tx[r.eng.io.txPos]
    r.eng.io.txPos := r.eng.io.txPos + 1
    return
  if r.quit then
    let _ := exit 0
    r.closed := true
    return
  let c := readByte 0
  if c > 255 then
    r.closed := true
    return
  let last := feed (&mut r.eng.io) c.toUInt8
  if !last then return
  if r.served.val < 1000000000 then
    Mono.incr (&mut r.served)
    r.quit := serve (&mut r.eng) (&r.cfg) r.served.val
    return
  r.quit := serve (&mut r.eng) (&r.cfg) r.served.val

/-- A byte read, under the contract of `readByte`, is at most 256. -/
theorem read_bound {a : UInt64} {w : World} {e : Event}
    (post : ∀ e', w ++ [e] = w ++ [e'] → readByte.Assumption e' → readByte.Post 0 a)
    (assumed : Trace.Always readByte.Assumption [e]) : a.toNat ≤ 256 :=
  post e rfl (by simpa using assumed)

/-- A word below 256 is its byte. -/
theorem byte_of {a : UInt64} {x : Nat} (h : a.toNat = x) (small : a.toNat < 256) :
    a.toUInt8.toNat = x := by
  subst h
  simp [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt small]

mp prove act by
  intro ctx _ world r
  intros
  have h1 := exit.triple ctx
  have h2 := putByte.triple ctx
  have h3 := readByte.triple ctx
  have := r.eng.io.lenOk
  have := r.eng.io.posOk
  have := r.eng.io.hdrOk
  have := r.eng.io.lenHiOk
  have := r.eng.io.leftOk
  have := r.eng.io.flenOk
  have := r.eng.io.gotOk
  vcgen [act, act.Pre, act.Post, h1, h2, h3, Millipede.Spec.bind_ite,
    Millipede.Effect.bindJoin_triple]
  all_goals clear h1 h2 h3
  all_goals simp only [act.Pre, feed.Pre, serve.Pre, Mono.incr.Pre, Server.Wf,
    decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true,
    Nat.not_lt] at *
  all_goals mp_split_hyps
  all_goals try subst_vars
  all_goals first
    | contradiction
    | (dsimp only [usize] at *; omega)
    | (simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *; omega)
    | (simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *; omega)
    | exact ‹r.eng.io.Wf›.1
    | refine ⟨_, rfl, ?_⟩
    | exact ⟨‹_›, ‹_›, ‹_›⟩
    | (exfalso; apply ‹¬(_ ∧ _)›; exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    | skip
  -- an exit after the close
  case vc1 => exact ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, trivial, fun _ => moves_exit ‹_› (.inl ‹_›) ‹_›⟩
  -- the next byte of the response
  case vc2 =>
    refine ⟨⟨‹_›, ‹_›, ‹_›, ?_, ‹_›⟩, trivial,
      fun _ => moves_put ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› rfl rfl rfl rfl⟩
    have wf : r.eng.io.Wf := ‹_›
    simp only [Io.Wf, Io.Framed] at wf ⊢
    exact ⟨wf.1, fun _ => wf.2 (by dsimp only [usize] at *; omega)⟩
  -- an exit after a request to quit
  case vc12 =>
    exact ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, trivial,
      fun _ => moves_exit ‹_› (.inr ⟨‹r.quit = true → r.eng.io.hdr = 0› ‹_›, ‹_›⟩) rfl⟩
  -- the end of input
  case vc13 =>
    refine ⟨⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, trivial, fun hA => moves_end ‹_› ‹_› ‹_› ?_ rfl⟩
    have := read_bound ‹_› hA
    simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
    omega
  -- a byte of a request that is not its last
  case vc15 =>
    have fed := ‹feed.Post _ _ false _›
    refine ⟨⟨‹_›, ‹_›, ‹_›, ?_, fun h => absurd h (by simp [*])⟩, trivial,
      fun _ => moves_read ‹_› ‹_› ‹_› (byte_of ‹_› ‹_›) ‹_› ‹_› rfl⟩
    obtain ⟨len, pos, -, left, -⟩ := fed
    unfold Io.Wf
    exact ⟨left, fun _ => by dsimp only [usize] at *; omega⟩
  -- the last byte of a request, whose response is written
  all_goals
    have fed := ‹feed.Post _ _ true _›
    obtain ⟨inv, start, framed, hdr, -⟩ := ‹serve.Post _ _ _ _ _›
    obtain ⟨-, -, -, -, h0, -⟩ := fed
    have z := hdr.trans (h0 rfl)
    refine ⟨⟨inv, ‹_›, ‹_›, ?_, fun _ => z⟩, trivial,
      fun _ => (moves_last ‹_› ‹_› ‹_› (byte_of ‹_› ‹_›) ‹feed.Post _ _ true _›).trans
        (congrArg some (phaseOf_owed ‹_› start framed).symm)⟩
    unfold Io.Wf
    exact ⟨fun h => absurd (z.symm.trans h) (by decide), fun _ => ⟨z, framed⟩⟩

-- reset the connection and owe the client the greeting, a response of identifier 0 whose value is
-- `kv1`, which `val` holds afterwards
attribute [local grind =] Io.Framed in
mp def greet (io : &mut Io) (val : &mut Arr UInt8 32)
    ensures io'.hdr = 0 ∧ io'.txPos = 0 ∧ io'.Framed : Unit := do
  io.hdr := 0
  io.txPos := 0
  val[0] := 107
  val[1] := 118
  val[2] := 49
  let n := respond (&mut io.tx) statusOk 0 (&val) 3
  io.txLen := n

-- set the configuration, empty the store, and owe the client the greeting
attribute [local grind =] Server.Wf Io.Wf Io.Framed cfg0 in
mp def setup (r : &mut Server)
    ensures r'.Wf ∧ r'.cfg = cfg0 ∧ r'.closed = false ∧ r'.eng.io.txPos = 0 ∧ r'.eng.io.Framed :
    Unit := do
  r.cfg := ⟨16, 32⟩
  r.closed := false
  r.quit := false
  Store.clear (&mut r.eng.store)
  greet (&mut r.eng.io) (&mut r.eng.rep.val)

/-- Writing the first byte of the greeting moves the monitor from its start. -/
theorem moves_first {r r' : Server} {e : Event} (wf : r.Wf) (open_ : r.closed = false)
    (start : r.eng.io.txPos = 0) (framed : r.eng.io.Framed) (name : e.call.name = putName)
    (args : e.call.args = [(r.eng.io.tx[0]'idx0).toNat]) (open' : r'.closed = false)
    (pos : r'.eng.io.txPos = 1) (len : r'.eng.io.txLen = r.eng.io.txLen)
    (tx : r'.eng.io.tx = r.eng.io.tx) (hdr : r'.eng.io.hdr = r.eng.io.hdr) :
    protocol.run .owed [e] = some (phaseOf r') := by
  have two := framed.1
  rw [← phaseOf_owed open_ start framed]
  refine moves_put wf.2.2.2.1 open_ (by rw [start]; dsimp only [usize] at *; omega)
    (by rw [start]; decide) name ?_ open'
    (by rw [pos, start]) len tx hdr
  simp only [start]
  exact args

-- set the server up and write the first byte of the greeting
set_option mp.autoProve false in
mp def kvInit (r : &mut Server) (io : &Cap "stdio") effects [stdio] events [stdio ≤ 1]
    ensures r'.Wf ∧ r'.cfg = cfg0 ∧
      (Trace.Always readByte.Assumption events → protocol.run .owed events = some (phaseOf r')) :
    Unit := do
  setup (&mut r)
  let _ := putByte r.eng.io.tx[0]
  r.eng.io.txPos := 1

mp prove kvInit by
  intro ctx _ world r
  intros
  have h2 := putByte.triple ctx
  vcgen [kvInit, kvInit.Pre, kvInit.Post, h2, Millipede.Spec.bind_ite,
    Millipede.Effect.bindJoin_triple]
  all_goals clear h2
  all_goals simp only [kvInit.Pre, kvInit.Post, setup.Pre, setup.Post] at *
  all_goals mp_split_hyps
  all_goals try subst_vars
  -- the ghost fields of the root after `setup` bound its counts
  all_goals try (exfalso; apply ‹¬_›
                 first
                   | exact Io.hdrOk _ | exact Io.lenHiOk _ | exact Io.leftOk _ | exact Io.flenOk _
                   | exact Io.gotOk _ | exact Io.lenOk _
                   | (have := (‹Io.Framed _›).1; dsimp only [usize] at *; omega))
  refine ⟨_, rfl, ?_, ‹_›, fun _ => ?_⟩
  case refine_2 =>
    apply moves_first ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    all_goals first | rfl | assumption
  have wf : Server.Wf _ := ‹_›
  have := (‹Io.Framed _›).1
  unfold Server.Wf Io.Wf at *
  simp only at *
  exact ⟨wf.1, wf.2.1, wf.2.2.1, ⟨wf.2.2.2.1.1, fun _ => wf.2.2.2.1.2 (by dsimp only [usize] at *; omega)⟩,
    wf.2.2.2.2⟩

mp program kv units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Mono, Millipede.Lib.Map,
  Millipede.Lib.Links, Millipede.Examples.LruCache, Millipede.Examples.WireA,
  Millipede.Examples.KvProto, Millipede.Examples.KvStore]
  (root : Server) init kvInit step act
  trace (fun r t => protocol.Conforms phaseOf r t ∧ r.Wf ∧ r.cfg = cfg0) invariant fun _ => True

/-- The program assumes of the world at least the contract of `readByte`. -/
theorem assumed_reads {t : List Event} (assumed : Trace.Always kv.Assumed t) :
    Trace.Always readByte.Assumption t :=
  assumed.mono fun _ h => by simpa [kv.Assumed] using h

/-- The program's trace invariant holds: `kvInit` moves the monitor from its start, where the
greeting is owed, and leaves the root well formed with its configuration set, and each action
moves the monitor on and keeps the root well formed and the configuration as it was. -/
public theorem kv_traceObligations : kv.TraceObligations where
  establishes _ _ _ _ _ assumed post :=
    ⟨Trace.Monitor.Conforms.init (post.2.2 (assumed_reads assumed)), post.1, post.2.1⟩
  preserves _ _ _ _ _ inv _ assumed post :=
    ⟨inv.1.step (post.1.2.2 (assumed_reads assumed)), post.1.1, post.1.2.1.trans inv.2.2⟩
  enables _ _ inv := inv.2.1

open Link Sim in
/-- Where the headline theorem holds of the program, its sources meet their obligations, the
contracts of its reactor are those of `kvInit` and `act`, and the oracle meets the contract of
`readByte`, the protocol accepts every prefix of the compiled program's trace: the server answers
each request with one response, and after it closes it only exits. -/
public theorem kv_conforms {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) kv)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning kv specs)
    (contracts : specs.contracts kv.init = kvInit.coreSpec.contract ∧
      specs.contracts kv.step = act.coreSpec.contract)
    (meets : OracleMeets oracle kv.Assumed)
    (starts : Reactor.start toolchain.width kv = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → protocol.Accepts trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor kv_traceObligations
      ⟨protocol.accepts_prefixClosed, ⟨protocol.start, rfl⟩, fun _ _ h => h.1.accepts⟩ contracts)
    meets starts

end Millipede.Examples.Kv

mp unit
