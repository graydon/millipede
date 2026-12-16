module

public import Millipede.Examples.Kv.KvStore
public import Millipede.Examples.Kv.KvWire
public import Millipede.Lib.Mono
public import Millipede.Link.Traces

/-!
# A key-value server that conforms to its protocol

`kv` serves the protocol of `KvProto` over standard input and output, with the store of `KvStore`.
Its `init` sets the configuration, empties the store and owes the client a greeting, a response
frame of identifier 0 whose value is `kv1`, and writes its first byte. Each step then performs four
actions in a loop of `act`, each of them one byte of I/O: it writes the next byte of a response while one
is pending, and otherwise reads the next byte of a request. A request whose bytes span several
steps is assembled across them in the root, and the read of a request's last byte serves it and
writes its response into the root's output buffer. The end of input closes the server, and so
does the response to a request to quit, after which the next action exits.

The root's configuration is frozen after `init`, and a monotone counter counts the requests served,
which a request for statistics reports. `act` says in its contract that the protocol's monitor
moves from the root's phase before the action to its phase after it, so the monitor's state is a
function of the root, `phaseOf`, and costs nothing at run time. Its budget is two events of
standard I/O and two of the process, the sum of its branches, and the step's is four times that. The
program's trace invariant is conformance to the monitor, the root's well-formedness `Server.Wf`
and the frozen configuration.

The automation proves the contracts of `act`, `kvStep` and `kvInit`. It steps the monitor over each
path's events with `monitor_step` and gives `grind` the phase functions, which each definition
lists. The step's loop states in its `invariant` clause that the root stays well formed, its
configuration as it was and the monitor's run over the events so far, so each action's
precondition `Server.Wf` holds, and the proof that the step keeps the frozen configuration reads
the clause without the monitor's run.

The same contracts say that the monitor `Spec.wire` of `KvWire`, the protocol with the model's
answers, moves from `connOf` of the root before the call to `connOf` of the root after it. `feed`
reads a byte as the model's `Input.feed` does, which `feed_input` states, and `serve` answers a
frame as the model's `answerFrame` does and owes the encoding of the response. `Io.owed_next` and
`feed_input` carry patterns for `grind`, which then proves the conjuncts of the monitor like those
of `protocol`. `KvServes` states the theorem over the compiled program's trace.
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

/-- The count at which the server stops counting requests, the model's `Spec.countMax`. -/
public abbrev servedMax : UInt64 := 1000000000

/-- The actions, each one byte of I/O, that a step of the server performs. -/
public abbrev actsPerStep : Nat := 4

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

/-- Where the stream of requests is, read from the connection's bytes: between frames, after the
first byte of a length, or within a body of `flen` bytes with `left` still to come and its first
bytes kept in `rx`. -/
@[expose] public def Io.input (io : Io) : Spec.Input :=
  if io.hdr = 0 then .idle
  else if io.hdr = 1 then .lenHi io.lenHi
  else .body io.flen io.left (bytesOf io.rx io.got)

/-- The bytes of the pending response not yet written. -/
@[expose] public def Io.owed (io : Io) : List Nat :=
  ((io.tx.toList.take io.txLen).drop io.txPos).map UInt8.toNat

/-- The connection as the model sees it, read from the root: the store's view and the count of
requests served, where the stream of requests is, the bytes owed, and whether the server has
closed. -/
@[expose] public def connOf (r : Server) : Spec.Conn :=
  ⟨⟨r.eng.store.view, r.served.val.toNat⟩, r.eng.io.input, r.eng.io.owed, r.closed⟩

/-- Nothing is owed once the response is written. -/
public theorem Io.owed_nil (io : Io) (h : io.txLen ≤ io.txPos) : io.owed = [] := by
  simp [Io.owed]; omega

/-- The bytes owed while a response is pending are its next byte and those owed once it is
written. -/
public theorem Io.owed_next {io io' : Io} (h : io.txPos < io.txLen) (pos : io'.txPos = io.txPos + 1)
    (tx : io'.tx = io.tx) (len : io'.txLen = io.txLen) :
    io.owed = (io.tx[io.txPos]'(by have := io.lenOk; omega)).toNat :: io'.owed := by
  have := io.lenOk
  simp only [Io.owed, pos, tx, len]
  rw [← List.map_cons, List.drop_eq_getElem_cons (by simp; omega)]
  simp

grind_pattern Io.owed_next => io.owed, io'.owed

/-- Writing byte `j` of an array and keeping one more byte keeps that byte after the others. -/
public theorem bytesOf_set {m j : Nat} (a : Arr UInt8 m) (h : j < m) (c : UInt8) :
    bytesOf (a.set j c h) (j + 1) = bytesOf a j ++ [c.toNat] := by
  rw [bytesOf_succ _ h]
  simp only [bytesOf, Vector.getElem_set_self, List.append_cancel_right_eq, Vector.toList_set,
    List.take_set]
  rw [List.set_eq_of_length_le (by simp; omega)]

-- read the byte `c` of a request, and say whether it is the request's last: the first byte of the
-- length, the second, which starts the body or ends an empty request, or a byte of the body, which
-- is kept while `rx` has room
attribute [local grind =] bytesOf_set in
mp def feed (io : &mut Io) (c : UInt8) requires io.hdr = 2 → 1 ≤ io.left
    ensures io'.txLen = io.txLen ∧ io'.txPos = io.txPos ∧ io'.tx = io.tx ∧
      (io.hdr = 1 → io'.flen = io.lenHi * 256 + c ∧ io'.got = 0) ∧
      (io.hdr = 2 → io'.flen = io.flen ∧ (io.got < 64 → io'.got = io.got + 1 ∧
        bytesOf io'.rx io'.got = bytesOf io.rx io.got ++ [c]) ∧
        (64 ≤ io.got → io'.got = io.got ∧ io'.rx = io.rx)) ∧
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
  if io.got < bufLen then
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

/-- A byte that `feed` reads moves the place in the stream as the model's `Input.feed` does: to
the place after it, or to the end of the frame it completes, whose length and first bytes the
connection then holds. -/
theorem feed_input {io io' : Io} {c : UInt8} {last : Bool} (h : feed.Post io c last io') :
    Spec.Input.feed c.toNat io.input =
      if last then .frame io'.flen (bytesOf io'.rx io'.got) else .more io'.input := by
  obtain ⟨-, -, -, f1, f2, -, -, h0, h1, h2⟩ := h
  have hdr := io.hdrOk
  have hgot := io.gotOk
  by_cases c0 : io.hdr = 0
  · obtain ⟨rfl, d1, d2⟩ := h0 c0
    simp [Io.input, Spec.Input.feed, c0, d1, d2]
  by_cases c1 : io.hdr = 1
  · obtain ⟨fl, fg⟩ := f1 c1
    by_cases z : io.lenHi * 256 + c.toNat = 0
    · obtain rfl := (h1 c1).1 z
      simp only [Io.input, Spec.Input.feed, c1, z, fl, fg, ↓reduceIte, bytesOf_zero,
        Nat.one_ne_zero]
    · obtain ⟨rfl, d1, d2⟩ := (h1 c1).2 z
      simp only [Io.input, Spec.Input.feed, c1, z, fl, fg, d1, d2, ↓reduceIte, bytesOf_zero,
        Bool.false_eq_true, Nat.one_ne_zero]
      rfl
  · have c2 : io.hdr = 2 := by omega
    obtain ⟨fl, fsome, fnone⟩ := f2 c2
    have hlen : (bytesOf io.rx io.got).length = io.got := by simp; omega
    by_cases z : io.left ≤ 1
    · obtain rfl := (h2 c2).1 z
      by_cases g : io.got < 64
      · simp [Io.input, Spec.Input.feed, c0, c1, z, fl, (fsome g).2, hlen, g, Spec.frameMax]
      · obtain ⟨fg, fr⟩ := fnone (by omega)
        simp [Io.input, Spec.Input.feed, c0, c1, z, fl, fg, fr, hlen, g, Spec.frameMax]
    · obtain ⟨rfl, d1, d2⟩ := (h2 c2).2 (by omega)
      by_cases g : io.got < 64
      · simp [Io.input, Spec.Input.feed, c0, c1, z, fl, (fsome g).2, hlen, g, Spec.frameMax, d1,
          d2]
      · obtain ⟨fg, fr⟩ := fnone (by omega)
        simp [Io.input, Spec.Input.feed, c0, c1, z, fl, fg, fr, hlen, g, Spec.frameMax, d1, d2]

grind_pattern feed_input => feed.Post io c last io'

/-- A byte read as a word is the same byte. -/
theorem byte_of {a : UInt64} (h : a.toNat < 256) : a.toUInt8.toNat = a.toNat := by
  simp [UInt64.toNat_toUInt8]; omega

-- parse the first `n` bytes of `rx` as a request
set_option mp.autoProve false in
mp def parseFrame (rx : &Arr UInt8 64) (n : usize) (q : &mut Request) requires n ≤ 64
    ensures Spec.decode (bytesOf rx n) =
      if result = 0 then .ok q'.spec else .error ⟨result, q'.id.toNat, []⟩ : UInt8 :=
  parse (&rx[0...<n]) (&mut q)

mp prove parseFrame by
  mp_vcgen
  -- the slice is the first `n` bytes
  all_goals simp only [parseFrame.Pre] at *
  all_goals first | trivial | (unfold sizeMax; omega) | (exfalso; omega) | skip
  -- the slice is the first `n` bytes
  all_goals
    have hx : x.toList = rx.toList.take n := by
      by_cases h64 : n = 64 <;> simp_all [List.take_of_length_le]
    have hp := ‹parse.Post _ _ _ _›
    simp only [parse.Post, hx] at hp
    simpa [parseFrame.Post, bytesOf, List.map_take] using hp

/-- A status is 0 exactly when its number is. -/
theorem toNat_eq_zero {a : UInt8} : a.toNat = 0 ↔ a = 0 := by
  rw [← UInt8.toNat_inj]; rfl

-- serve the request whose body `e.io` has read, with the statistic `served`, and write its
-- response; say whether the request asks the server to quit
set_option mp.autoProve false in
mp def serve (e : &mut Engine) (cfg : &Config) (served : UInt64)
    requires e.store.cache.Inv ∧ cfg.maxKey.toNat ≤ 16 ∧ cfg.maxVal.toNat ≤ 32
    ensures e'.store.cache.Inv ∧ e'.io.txPos = 0 ∧ e'.io.Framed ∧ e'.io.hdr = e.io.hdr ∧
      e'.io.lenHi = e.io.lenHi ∧
      (cfg.maxKey.toNat = 16 → cfg.maxVal.toNat = 32 →
        ((⟨e.store.view, served⟩ : Spec.Model).answerFrame e.io.flen
          (bytesOf e.io.rx e.io.got)).after = ⟨e'.store.view, served⟩ ∧
        e'.io.owed = ((⟨e.store.view, served⟩ : Spec.Model).answerFrame e.io.flen
          (bytesOf e.io.rx e.io.got)).response.encode) : Bool := do
  e.io.txPos := 0
  if e.io.flen > bufLen then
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
    return e.req.op == opQuit
  | err s =>
    let n := respond (&mut e.io.tx) s e.req.id (&e.rep.val) 0
    e.io.txLen := n
    return false

mp prove serve by
  intro e cfg served
  vcgen [serve, serve.Pre, serve.Post]
  all_goals simp only [serve.Pre, serve.Post, respond.Pre, respond.Post, parseFrame.Pre,
    handle.Pre, handle.Post, Io.Framed] at *
  all_goals try refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | contradiction | grind [Request.idOk, Reply.vlenOk, Io.gotOk, Io.lenOk] | skip
  -- the response written is the model's, and the store's view is the model's after the request
  all_goals
    intro hk hv
    simp only [parseFrame.Post, decide_eq_true_eq, bne_iff_ne, ne_eq, Decidable.not_not] at *
    mp_split_hyps
    try subst_vars
    by_cases hf : 64 < e.io.flen <;>
      simp only [Spec.Model.answerFrame, Spec.frameMax, hf, ↓reduceIte] <;>
      simp_all [Io.owed, written, List.map_take, Spec.Response.encode, Reply.response, bytesOf,
        Spec.Status.tooLarge, toNat_eq_zero]

-- perform one action: exit after a close, write the next byte of a pending response, exit after a
-- request to quit, or read the next byte of a request, serving it when it is the last
-- the monitor's run reads the phase of the root before and after the action
attribute [local grind =] phaseOf Io.phase Phase.read Phase.write Phase.exits Server.Wf Io.Wf
  Io.Framed connOf Spec.Conn.step Spec.Conn.read Spec.Conn.write Spec.Conn.exit Io.input Io.owed_nil
  Spec.Input.isIdle byte_of Spec.Model.serveFrame Spec.Model.receive Spec.countMax
  cfg0 in
mp def act (r : &mut Server) (io : &Cap "stdio") (proc : &Cap "proc") effects [stdio, proc]
    events [stdio ≤ 2, proc ≤ 2] requires r.Wf
    ensures r'.Wf ∧ r'.cfg = r.cfg ∧
      (Trace.Always readByte.Assumption events → protocol.run (phaseOf r) events = some (phaseOf r')) ∧
      (r.cfg = cfg0 → Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (connOf r) events = some (connOf r')) :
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
  let c := readByte stdinFd
  if c ≥ endOfInput then
    r.closed := true
    return
  let last := feed (&mut r.eng.io) c.toUInt8
  if !last then return
  if r.served.val < servedMax then
    Mono.incr (&mut r.served)
    r.quit := serve (&mut r.eng) (&r.cfg) r.served.val
    return
  r.quit := serve (&mut r.eng) (&r.cfg) r.served.val

-- reset the connection and owe the client the greeting, a response of identifier 0 whose value is
-- `kv1`, which `val` holds afterwards
/-- The first three bytes of a value after `greet` writes `kv1` to them. -/
theorem take_kv1 (v : Vector UInt8 32) (h0 : 0 < 32) (h1 : 1 < 32) (h2 : 2 < 32) :
    List.take 3 (List.map UInt8.toNat (((v.set 0 107 h0).set 1 118 h1).set 2 49 h2).toList) =
      [107, 118, 49] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

set_option mp.autoProve false in
mp def greet (io : &mut Io) (val : &mut Arr UInt8 valMax)
    ensures io'.hdr = 0 ∧ io'.txPos = 0 ∧ io'.Framed ∧ io'.owed = Spec.greeting.encode :
    Unit := do
  io.hdr := 0
  io.txPos := 0
  val[0] := 'k'
  val[1] := 'v'
  val[2] := '1'
  let n := respond (&mut io.tx) statusOk 0 (&val) 3
  io.txLen := n

mp prove greet by
  intro io val
  vcgen [greet, greet.Pre, greet.Post]
  all_goals simp only [greet.Pre, greet.Post, respond.Pre, respond.Post, Io.Framed] at *
  all_goals try refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first | contradiction | grind | skip
  all_goals
    mp_split_hyps
    simp_all [Io.owed, written, List.map_take, Spec.greeting, Spec.Response.encode, Spec.Status.ok,
      take_kv1]

-- set the configuration, empty the store, and owe the client the greeting
attribute [local grind =] Server.Wf Io.Wf Io.Framed cfg0 connOf Io.input Spec.Conn.start in
mp def setup (r : &mut Server)
    ensures r'.Wf ∧ r'.cfg = cfg0 ∧ r'.closed = false ∧ r'.eng.io.txPos = 0 ∧ r'.eng.io.Framed ∧
      connOf r' = Spec.Conn.start r.served.val.toNat :
    Unit := do
  r.cfg := ⟨16, 32⟩
  r.closed := false
  r.quit := false
  Store.clear (&mut r.eng.store)
  greet (&mut r.eng.io) (&mut r.eng.rep.val)

-- perform four actions, so that a step reads or writes up to four bytes; the loop's clause carries
-- each action's precondition to the next and both monitors' runs over the events so far
attribute [local grind =] Server.Wf in
public mp def kvStep (r : &mut Server) (io : &Cap "stdio") (proc : &Cap "proc") effects [stdio, proc]
    events [stdio ≤ 8, proc ≤ 8] requires r.Wf
    ensures r'.Wf ∧ r'.cfg = r.cfg ∧
      (Trace.Always readByte.Assumption events → protocol.run (phaseOf r) events = some (phaseOf r')) ∧
      (r.cfg = cfg0 → Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (connOf r) events = some (connOf r')) :
    Unit := do
  for _ in 0...<actsPerStep invariant _ _ => r'.Wf ∧ r'.cfg = r.cfg ∧
      (Trace.Always readByte.Assumption events → protocol.run (phaseOf r) events = some (phaseOf r')) ∧
      (r.cfg = cfg0 → Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (connOf r) events = some (connOf r')) do
    act (&mut r) (&io) (&proc)

-- set the server up and write the first byte of the greeting
attribute [local grind =] phaseOf Io.phase Phase.write Server.Wf Io.Wf Io.Framed connOf Io.input
  Spec.Conn.start Spec.Conn.step Spec.Conn.write in
public mp def kvInit (r : &mut Server) (io : &Cap "stdio") effects [stdio] events [stdio ≤ 1]
    ensures r'.Wf ∧ r'.cfg = cfg0 ∧
      (Trace.Always readByte.Assumption events → protocol.run .owed events = some (phaseOf r')) ∧
      (Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (Spec.Conn.start r.served.val.toNat) events = some (connOf r')) :
    Unit := do
  setup (&mut r)
  let _ := putByte r.eng.io.tx[0]
  r.eng.io.txPos := 1

mp program kv units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Mono, Millipede.Lib.Map,
  Millipede.Lib.Links, Millipede.Examples.Lru.LruCache, Millipede.Examples.Features.WireA,
  Millipede.Examples.Kv.KvProto, Millipede.Examples.Kv.KvStore]
  (root : Server) init kvInit step kvStep
  trace (fun r t => protocol.Conforms phaseOf r t ∧ r.Wf ∧ r.cfg = cfg0) invariant fun _ => True

/-- The program assumes of the world at least the contract of `readByte`. -/
public theorem assumed_reads {t : List Event} (assumed : Trace.Always kv.Assumed t) :
    Trace.Always readByte.Assumption t :=
  assumed.mono fun _ h => by simpa [kv.Assumed] using h

/-- The program's trace invariant holds: `kvInit` moves the monitor from its start, where the
greeting is owed, and leaves the root well formed with its configuration set, and each step
moves the monitor on and keeps the root well formed and the configuration as it was. -/
public theorem kv_traceObligations : kv.TraceObligations where
  establishes _ _ _ _ _ assumed post :=
    ⟨Trace.Monitor.Conforms.init (post.2.2.1 (assumed_reads assumed)), post.1, post.2.1⟩
  preserves _ _ _ _ _ inv _ assumed post :=
    ⟨inv.1.step (post.1.2.2.1 (assumed_reads assumed)), post.1.1, post.1.2.1.trans inv.2.2⟩
  enables _ _ inv := inv.2.1

open Link Sim in
/-- Where the headline theorem holds of the program, its sources meet their obligations, the
contracts of its reactor are those of `kvInit` and `kvStep`, and the oracle meets the contract of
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
      specs.contracts kv.step = kvStep.coreSpec.contract)
    (meets : OracleMeets oracle kv.Assumed)
    (starts : Reactor.start toolchain.width kv = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → protocol.Accepts trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor kv_traceObligations
      ⟨protocol.accepts_prefixClosed, ⟨protocol.start, rfl⟩, fun _ _ h => h.1.accepts⟩ contracts)
    meets starts

end Millipede.Examples.Kv

mp unit
