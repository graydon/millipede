module

public import Millipede.Lib.Bytes
public import Millipede.Examples.WireA

/-!
# The binary protocol of a key-value server

A client sends requests as frames: a big-endian 16-bit length, then that many bytes of body. The
body starts with a header of four big-endian fields, the opcode (one byte), the request's
identifier (four bytes), the length of the key and the length of the value (two bytes each), and
the key and the value follow it. The server answers each request with one response frame, a 16-bit
length and a body of a status byte, the request's identifier, the length of a value and the value.
This module holds the codec, which `KvStore`, `KvServer` and `KvClient` use, and the protocol as a
monitor over the messages between the server and a client, with the protocol of each party as its
projection.

`parse` reads a request's body through a read cursor, with the header's fields as byte-order
fields, so a little-endian read of one is a type error, and it checks that the lengths the header
gives add up to the body. `respond` writes a response through a write cursor, and its contract is
the response's encoding, `encodeResp`, built from `be16` of `WireA`, whose serialisers it calls.

The server reads and writes one byte per extern call, and it greets the client with a response
frame before it reads. `protocol` follows the frames in both directions: it reads the length of
each request from the bytes the server reads, allows no write until the request's last byte is
read, then reads the length of the response from the bytes the server writes and allows no read
until the response's last byte is written. So the server answers each request with exactly one
response frame, and the monitor refuses a read that would start the next request early, a second
response, and every event but an exit after the server closes. The end of input closes the server,
and so does an exit between frames.

`protocol` is the server's projection of `kvGlobal`, a monitor over the messages in both
directions, along `kvPort`, which reads a read as a byte received, a write as a byte sent and an
exit as the close of the output. A client reaches the world through the same externs, so
`clientProtocol`, the client's projection along the same port, is the protocol seen from the other
end.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Kv

open Millipede Millipede.Lib Millipede.Examples.Wire

/-! ## The world -/

mp extern c "mp_readbyte" readByte (fd : UInt64) effects [stdio.in] stack 32 cost 64
  ensures result ≤ 256 : UInt64
mp extern c "mp_putbyte" putByte (b : UInt8) effects [stdio.out] stack 32 cost 64 : UInt64
mp extern syscall 60 exit (status : UInt64) effects [proc] : UInt64

/-- The name of the C function that reads a byte. -/
public abbrev readName : ExternName := .cfn "mp_readbyte"

/-- The name of the C function that writes a byte. -/
public abbrev putName : ExternName := .cfn "mp_putbyte"

/-! ## The monitor -/

/-- Where the server is in the protocol. A state that reads or writes a frame's body counts the
bytes left, at least one. This is proof-only data. -/
public inductive Phase where
  /-- between requests, before the first byte of a request's length -/
  | idle
  /-- the first byte of a request's length is read -/
  | lenHi (hi : Nat)
  /-- the body of a request is read, with `left` bytes to go -/
  | body (left : Nat)
  /-- the request is read and its response is owed -/
  | owed
  /-- the first byte of the response's length is written -/
  | outHi (hi : Nat)
  /-- the body of the response is written, with `left` bytes to go -/
  | outBody (left : Nat)
  /-- the server has closed, and only exits follow -/
  | closed
  deriving @[expose] DecidableEq

/-- The phase after the server reads a byte, or `256` at the end of input. -/
@[expose] public def Phase.read (c : Nat) : Phase → Option Phase
  | .idle => if c < 256 then some (.lenHi c) else if c = 256 then some .closed else none
  | .lenHi hi =>
    if c < 256 then (if hi * 256 + c = 0 then some .owed else some (.body (hi * 256 + c)))
    else if c = 256 then some .closed else none
  | .body left =>
    if c < 256 then (if left ≤ 1 then some .owed else some (.body (left - 1)))
    else if c = 256 then some .closed else none
  | _ => none

/-- The phase after the server writes the byte `b`. -/
@[expose] public def Phase.write (b : Nat) : Phase → Option Phase
  | .owed => if b < 256 then some (.outHi b) else none
  | .outHi hi =>
    if b < 256 then (if hi * 256 + b = 0 then some .idle else some (.outBody (hi * 256 + b)))
    else none
  | .outBody left => if b < 256 then (if left ≤ 1 then some .idle else some (.outBody (left - 1)))
    else none
  | _ => none

/-- The phases between frames and after the close, where the server may exit. -/
@[expose] public def Phase.exits : Phase → Bool
  | .idle | .closed => true
  | _ => false

/-- The protocol between the server and a client, as a monitor over the messages between them: the
server owes the client a greeting, a response frame, before the client sends anything; a byte to
the server moves the monitor as a read of the server does, and a byte to the client as a write. The
client may hang up at any point and the server only between frames or after the end of its input.
A party may see the end of its input wherever it reads, because the other party may fail, and the
server reads it as the client's close. -/
@[expose] public def kvGlobal : Trace.Monitor Phase (Trace.Msg Trace.Chunk) where
  start := .owed
  step phase m :=
    match m.dir, m.payload with
    | .toServer, .byte c => if c < 256 then phase.read c else none
    | .toServer, .eof => phase.read 256
    | .toServer, .close => some .closed
    | .toClient, .byte b => phase.write b
    | .toClient, .eof => some .closed
    | .toClient, .close => if phase.exits then some .closed else none

/-- What an event of either party is in the conversation: a read is the byte it receives, or the
end of its input as 256; a write is the byte it sends; an exit closes its output. Both parties
reach the world through the externs of this module. -/
@[expose] public def kvPort (e : Event) : Option (List (Trace.Port Trace.Chunk)) :=
  if e.call.name = readName then
    if e.answer.result % 2 ^ 64 < 256 then some [.recv (.byte (e.answer.result % 2 ^ 64))]
    else if e.answer.result % 2 ^ 64 = 256 then some [.recv .eof]
    else none
  else if e.call.name = putName then
    if e.call.args.length = 1 then some [.send (.byte (e.call.args.headD 0))] else none
  else if e.call.name = .syscall 60 then some [.send .close]
  else none

/-- The server's protocol, the server's projection of `kvGlobal`: the server owes the client a
greeting before it reads anything; a read moves the monitor by the byte read, a write by the byte
written, and an exit is allowed only between frames or after the close. -/
@[expose] public def protocol : Trace.Monitor Phase := kvGlobal.project kvPort .server

/-- The client's protocol, the client's projection of `kvGlobal`: the client reads the greeting,
then writes each request and reads its response; it may see the end of its input wherever it reads
and exit at any point. -/
@[expose] public def clientProtocol : Trace.Monitor Phase := kvGlobal.project kvPort .client

/-! ## Requests -/

/-- The header of a request as it lies at the start of the body. This is data. -/
public structure ReqHeader where
  /-- what the request asks: 1 get, 2 put, 3 delete, 4 statistics, 5 quit -/
  op : UInt8
  /-- the request's identifier, which the response echoes -/
  id : BE4
  /-- the length of the key -/
  klen : BE2
  /-- the length of the value -/
  vlen : BE2
  deriving Data

/-- A request read from a frame, with its key and value in fixed-size buffers. This is data with
two ghost fields, the bounds of the lengths. -/
public structure Request where
  /-- what the request asks -/
  op : UInt8
  /-- the request's identifier, below `2^32` -/
  id : UInt64
  /-- the length of the key -/
  klen : usize
  /-- the length of the value -/
  vlen : usize
  /-- the key, in its first `klen` bytes -/
  key : Arr UInt8 16
  /-- the value, in its first `vlen` bytes -/
  val : Arr UInt8 32
  /-- the key fits its buffer -/
  klenOk : klen ≤ 16
  /-- the value fits its buffer -/
  vlenOk : vlen ≤ 32
  /-- the identifier fits four bytes -/
  idOk : id.toNat < 2 ^ 32
  deriving Data

/-- The status of a response: the request succeeded. -/
public abbrev statusOk : UInt8 := 0
/-- The status of a response: the key has no value. -/
public abbrev statusMissing : UInt8 := 1
/-- The status of a response: the request is malformed. -/
public abbrev statusBad : UInt8 := 2
/-- The status of a response: the request's frame is longer than the server reads. -/
public abbrev statusTooLarge : UInt8 := 3

-- read the request in the body `f` into `q`, and give `statusOk`, or `statusBad` when the body is
-- shorter than a header, the key or the value is longer than its buffer, or the lengths of the
-- header do not add up to the body; a body shorter than a header leaves the identifier 0
mp def parse (f : &[UInt8]) (q : &mut Request) : UInt8 := do
  let mut c := f.cursor
  q.id := 0
  if c.len < 9 then return statusBad
  let h : ReqHeader := ⟨c[0], ⟨#v[c[1], c[2], c[3], c[4]]⟩, ⟨#v[c[5], c[6]]⟩, ⟨#v[c[7], c[8]]⟩⟩
  c.advance 9
  let klen := BE2.get h.klen
  let vlen := BE2.get h.vlen
  q.op := h.op
  q.id := BE4.get h.id
  if klen > 16 || vlen > 32 then return statusBad
  let k := klen.toUsize
  let v := vlen.toUsize
  if c.len != k + v then return statusBad
  q.klen := k
  q.vlen := v
  for j in 0...<16 do
    if j < k then q.key[j] := c[j]
  for j in 0...<32 do
    if j < v then q.val[j] := c[k + j]
  return statusOk

/-! ## Responses -/

/-- The encoding of a response frame: its length, the status, the identifier as two 16-bit halves,
the length of the value and the value. -/
@[expose] public def encodeResp (status id : Nat) (val : List Nat) : List Nat :=
  be16 (7 + val.length) ++ [status] ++ be16 (id / 65536) ++ be16 (id % 65536) ++
    be16 val.length ++ val

/-- A response frame is nine bytes and its value, which tells a caller where the position ends. -/
@[grind =] public theorem length_encodeResp (status id : Nat) (val : List Nat) :
    (encodeResp status id val).length = 9 + val.length := by
  simp [encodeResp, be16]; omega

/-- A reply of the store to a request: its status and a value. This is data with a ghost field. -/
public structure Reply where
  /-- the status of the response -/
  status : UInt8
  /-- the length of the value -/
  vlen : usize
  /-- the value, in its first `vlen` bytes -/
  val : Arr UInt8 32
  /-- the value fits its buffer -/
  vlenOk : vlen ≤ 32
  deriving Data

-- the proof of `putResp` reads the encoding of a response as the encodings of its fields
attribute [local grind =] encodeResp in
mp def putResp (w : &mut Writer UInt8) (status : UInt8) (id : UInt64) (val : &[UInt8])
    requires id < 2 ^ 32 ∧ val.len ≤ 32 ∧ w.pos + 9 + val.len ≤ w.end
    ensures w'.written = w.written ++ encodeResp status id (val.toList.map UInt8.toNat) :
    Unit := do
  putU16 (&mut w) (7 + val.len.toUInt64)
  w.put status
  putU16 (&mut w) (id / 65536)
  putU16 (&mut w) (id % 65536)
  putU16 (&mut w) val.len.toUInt64
  putBytes (&mut w) val

/-- The first byte of a response's buffer is in it. A public statement names this proof rather than
one the elaborator makes, which would be private to this module. -/
public theorem idx0 : 0 < 64 := by decide

/-- The second byte of a response's buffer is in it. -/
public theorem idx1 : 1 < 64 := by decide

/-- The response `respond` writes is a frame: its first two bytes give the length of the rest. -/
public theorem framed_of_written {tx : Arr UInt8 64} {n status id : Nat} {val : List Nat}
    (hw : written (tx.toList.map UInt8.toNat) n = encodeResp status id val)
    (hn : n = 9 + val.length) : (tx[0]'idx0).toNat * 256 + (tx[1]'idx1).toNat + 2 = n := by
  have h0 := congrArg (·[0]?) hw
  have h1 := congrArg (·[1]?) hw
  simp [written, encodeResp, be16, List.getElem?_take, hn] at h0 h1
  omega

-- write the response of status `status` and value the first `vlen` bytes of `val` to the request of
-- identifier `id` at the start of `tx`, and give its length
set_option mp.autoProve false in
mp def respond (tx : &mut Arr UInt8 64) (status : UInt8) (id : UInt64) (val : &Arr UInt8 32)
    (vlen : usize) requires id < 2 ^ 32 ∧ vlen ≤ 32
    ensures result = 9 + vlen ∧ written (tx'.toList.map UInt8.toNat) result =
      encodeResp status id ((val.toList.take vlen).map UInt8.toNat) ∧
      (tx'[0]'idx0).toNat * 256 + (tx'[1]'idx1).toNat + 2 = result : usize := do
  let mut w := tx.writer
  putResp (&mut w) status id (&val[0...<vlen])
  return w.pos

mp prove respond by
  intro tx status id val vlen
  vcgen [respond, respond.Pre, respond.Post]
  all_goals simp only [respond.Pre, respond.Post, putResp.Pre, putResp.Post] at *
  all_goals grind [framed_of_written]

end Millipede.Examples.Kv

mp unit
