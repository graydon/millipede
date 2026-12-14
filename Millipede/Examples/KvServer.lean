module

public import Millipede.Examples.KvStore
public import Millipede.Lib.Mono
public import Millipede.Link.Traces

/-!
# A key-value server that conforms to its protocol

`kv` serves the protocol of `KvProto` over standard input and output, with the store of `KvStore`.
Its `init` sets the configuration, empties the store and owes the client a greeting, a response
frame of identifier 0 whose value is `kv1`. Each step then performs up to 32 actions, one byte of
I/O each: it writes the next byte of a response while one is pending, and otherwise reads the next
byte of a request. A request whose bytes span several steps is assembled across them in the root,
and the read of a request's last byte serves it and writes its response into the root's output
buffer. The end of input closes the server, and so does the response to a request to quit, after
which the next action exits.

The root's configuration is frozen after `init`, and a monotone counter counts the requests served,
which a request for statistics reports. Each action is a call of `act`, whose contract says that
the protocol's monitor moves from the root's phase before the action to its phase after it, so the
monitor's state is a function of the root, `phaseOf`, and costs nothing at run time. `kvStep`
declares a budget of 32 events of standard I/O per step. The program's trace invariant is
conformance to the monitor, the root's well-formedness `Server.Wf` and the frozen configuration.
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

end Millipede.Examples.Kv
