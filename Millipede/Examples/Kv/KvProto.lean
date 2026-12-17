module

public import Millipede.Lib.Bytes
public import Millipede.Examples.Features.WireA
public import Millipede.Examples.Kv.KvModel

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
gives add up to the body. Its contract is the model's `decode`: the request it reads, or the status
and identifier of the refusal. `respond` writes a response through a write cursor, and its contract is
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

/-- The descriptor of standard input. -/
public abbrev stdinFd : UInt64 := 0

/-- What `readByte` gives at the end of input, one more than the largest byte. -/
public abbrev endOfInput : UInt64 := 256

/-- The bytes of the buffer a frame is read into or written from. -/
public abbrev bufLen : Nat := 64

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

/-- The bytes of a request's header: the opcode, the identifier and the two lengths. -/
public abbrev headerLen : Nat := 9

/-- The longest key a request holds, in bytes. -/
public abbrev keyMax : Nat := 16

/-- The longest value a request or a response holds, in bytes. -/
public abbrev valMax : Nat := 32

/-- The opcode of a request that reads a key. -/
public abbrev opGet : UInt8 := 1
/-- The opcode of a request that binds a key to a value. -/
public abbrev opPut : UInt8 := 2
/-- The opcode of a request that deletes a key. -/
public abbrev opDel : UInt8 := 3
/-- The opcode of a request for the server's statistics. -/
public abbrev opStats : UInt8 := 4
/-- The opcode of a request that ends the session. -/
public abbrev opQuit : UInt8 := 5

/-- The header of a request as it lies at the start of the body. This is data. -/
public structure ReqHeader where
  /-- what the request asks: `opGet`, `opPut`, `opDel`, `opStats` or `opQuit` -/
  op : UInt8
  /-- the request's identifier, which the response echoes -/
  id : BE4
  /-- the length of the key -/
  klen : BE2
  /-- the length of the value -/
  vlen : BE2
  deriving Data

/-- A request read from a frame, with its key and value in fixed-size buffers. This is data. -/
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
  key : Arr UInt8 keyMax
  /-- the value, in its first `vlen` bytes -/
  val : Arr UInt8 valMax
  deriving Data

/-- The lengths and identifier of a request fit its buffers and the four-byte wire field. -/
public abbrev Request.Bounds (q : Request) : Prop :=
  q.klen ≤ keyMax ∧ q.vlen ≤ valMax ∧ q.id.toNat < 2 ^ 32

/-- The request a `Request` holds, as the model of `KvModel` reads it. -/
@[expose] public def Request.spec (q : Request) : Spec.Request :=
  ⟨q.op.toNat, q.id.toNat, (q.key.toList.take q.klen).map UInt8.toNat,
    (q.val.toList.take q.vlen).map UInt8.toNat⟩

/-- The status of a response: the request succeeded. -/
public abbrev statusOk : UInt8 := 0
/-- The status of a response: the key has no value. -/
public abbrev statusMissing : UInt8 := 1
/-- The status of a response: the request is malformed. -/
public abbrev statusBad : UInt8 := 2
/-- The status of a response: the request's frame is longer than the server reads. -/
public abbrev statusTooLarge : UInt8 := 3

/-- A list of at least nine elements is its first nine and the rest. -/
theorem cons9 {α : Type} {l : List α} (h : 9 ≤ l.length) :
    l = l[0] :: l[1] :: l[2] :: l[3] :: l[4] :: l[5] :: l[6] :: l[7] :: l[8] :: l.drop 9 := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

/-- What `Spec.decode` reads from a body of at least nine bytes, by the fields of its header. -/
theorem decode_map {l : List UInt8} (h : 9 ≤ l.length) : Spec.decode (l.map UInt8.toNat) =
    if 16 < decodeBE [l[5], l[6]] ∨ 32 < decodeBE [l[7], l[8]] ∨
        l.length ≠ 9 + decodeBE [l[5], l[6]] + decodeBE [l[7], l[8]] then
      .error ⟨Spec.Status.bad, decodeBE [l[1], l[2], l[3], l[4]], []⟩
    else .ok ⟨l[0].toNat, decodeBE [l[1], l[2], l[3], l[4]],
      ((l.drop 9).take (decodeBE [l[5], l[6]])).map UInt8.toNat,
      (l.drop (9 + decodeBE [l[5], l[6]])).map UInt8.toNat⟩ := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ =>
    simp only [Spec.decode, Spec.num, decodeBE]
    simp; omega

/-- Every answer allowed by `readByte.Assumption` is at most `endOfInput`. -/
public theorem readByte_assumption_le {ctx : Millipede.Core.Ctx} {w : Millipede.World}
    {r : Millipede.Core.CallResult} {v : UInt64 × Millipede.World}
    (called : ctx.callExtern readName readByte.sig [Millipede.Data.toVal (0 : UInt64)] w = some r ∧
      (Millipede.Data.toVal v.1, ([] : List Millipede.Core.Val)) = (r.result, r.finals) ∧
      v.2 = r.world)
    {e : Millipede.Event} (he : v.2 = w ++ [e]) (ha : readByte.Assumption e) :
    v.1.toNat ≤ 256 := by
  have hp := Millipede.Effect.answers_of_called ⟨r, called⟩ e he ha 0 rfl
  simpa [readByte.Post, UInt64.le_iff_toNat_le, UInt64.reduceToNat] using hp

-- read the request in the body `f` into `q`, and give `statusOk`, or `statusBad` when the body is
-- shorter than a header, the key or the value is longer than its buffer, or the lengths of the
-- header do not add up to the body; a body shorter than a header leaves the identifier 0. The
-- request read, or the refusal, is the one `Spec.decode` reads.
set_option mp.autoProve false in
public mp def parse (f : &[UInt8]) (q : &mut Request)
    requires q.klen ≤ keyMax ∧ q.vlen ≤ valMax
    ensures q'.klen ≤ keyMax ∧ q'.vlen ≤ valMax ∧ q'.id.toNat < 2 ^ 32 ∧
      Spec.decode (f.toList.map UInt8.toNat) =
        if result = 0 then .ok q'.spec else .error ⟨result, q'.id.toNat, []⟩ : UInt8 := do
  let mut c := f.cursor
  q.id := 0
  if c.len < headerLen then return statusBad
  let h : ReqHeader := ⟨c[0], ⟨#v[c[1], c[2], c[3], c[4]]⟩, ⟨#v[c[5], c[6]]⟩, ⟨#v[c[7], c[8]]⟩⟩
  c.advance headerLen
  let k := (BE2.get h.klen).toUsize
  let v := (BE2.get h.vlen).toUsize
  q.op := h.op
  q.id := BE4.get h.id
  if k > keyMax || v > valMax then return statusBad
  if c.len != k + v then return statusBad
  q.klen := k
  q.vlen := v
  -- the bytes of the key before `j` are copied
  for j in 0...<keyMax invariant pref _ => q'.op = h.op ∧
      q'.id.toNat = decodeBE h.id.bytes.toList ∧ q'.klen = k ∧ q'.vlen = v ∧
      q'.key.toList.take (min pref.length k) = (f.toList.drop headerLen).take (min pref.length k) do
    if j < k then q.key[j] := c[j]
  -- the bytes of the value before `j` are copied
  for j in 0...<valMax invariant pref _ => q'.op = h.op ∧
      q'.id.toNat = decodeBE h.id.bytes.toList ∧ q'.klen = k ∧ q'.vlen = v ∧
      q'.key.toList.take k = (f.toList.drop headerLen).take k ∧
      q'.val.toList.take (min pref.length v) =
        (f.toList.drop (headerLen + k)).take (min pref.length v) do
    if j < v then q.val[j] := c[k + j]
  return statusOk

/-- Writing element `j` of `m` over a list that agrees with `m` before `j` makes them agree before
`j + 1`. -/
theorem take_set_succ {α : Type} {l m : List α} {j : Nat} (hl : l.take j = m.take j)
    (hj : j < l.length) (hm : j < m.length) :
    (l.set j m[j]).take (j + 1) = m.take (j + 1) := by
  apply List.ext_getElem?
  intro i
  have hi := congrArg (·[i]?) hl
  simp only [List.getElem?_take, List.getElem?_set] at hi ⊢
  by_cases h : i < j
  · simp_all [Nat.lt_succ_of_lt h, Nat.ne_of_gt h]
  · by_cases e : i = j
    · subst e; simp [hj, hm]
    · have : ¬ i < j + 1 := by omega
      simp [this]

/-- A copy's step that writes byte `j` of the `k` bytes from `d` makes the copy agree with them
one byte further. -/
theorem take_min_set {α : Type} {l l' : List α} {d j k : Nat}
    (hl : l.take (min j k) = (l'.drop d).take (min j k)) (hjk : j < k) (hj : j < l.length)
    (hm : d + j < l'.length) :
    (l.set j l'[d + j]).take (min (j + 1) k) = (l'.drop d).take (min (j + 1) k) := by
  rw [Nat.min_eq_left (by omega : j + 1 ≤ k)]
  rw [Nat.min_eq_left (Nat.le_of_lt hjk)] at hl
  have := take_set_succ hl hj (by simp; omega)
  rwa [List.getElem_drop] at this

/-- A copy's step past the `k` bytes it copies changes nothing. -/
theorem take_min_le {α : Type} {l m : List α} {j k : Nat}
    (hl : l.take (min j k) = m.take (min j k)) (hkj : k ≤ j) :
    l.take (min (j + 1) k) = m.take (min (j + 1) k) := by
  rwa [Nat.min_eq_right (by omega : k ≤ j + 1), ← Nat.min_eq_right hkj]

/-- An element of a slice's array is the slice's. -/
@[simp] theorem Slice.getElem_toVector {s : Slice UInt8} {i : Nat} (h : i < s.len) :
    s.toVector[i] = s.toList[i] := rfl

mp prove parse by
  mp_vcgen
  all_goals try simp only [parse.Post, parse.Pre, BE2.get.Post, BE4.get.Post, BE2.get.Pre,
    BE4.get.Pre, Slice.getElem_toVector, decide_eq_true_eq, Nat.zero_add, Nat.add_zero,
    Nat.sub_zero, Scalar.toNat, Scalar.bound, id, bne_iff_ne, ne_eq, UInt64.reduceToNat] at *
  all_goals mp_split_hyps
  all_goals try dsimp only at *
  all_goals try subst_vars
  all_goals try (have := f.bounded; unfold sizeMax at *; omega)
  -- a body shorter than a header is refused with the identifier 0
  case post.then =>
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp [Spec.decode, show f.toList.length < 9 by omega]
  -- the header's fields are the body's first nine bytes
  all_goals try simp only [Vector.toList_mk] at *
  all_goals try rw [decode_map (by omega)]
  all_goals try simp_all
  all_goals try omega
  -- the bytes of the key and of the value are copied one at a time
  all_goals try (
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    first
      | exact take_min_le ‹_› (by omega)
      | (rw [Vector.toList_set]
         exact take_min_set ‹_› (by omega) (by simp only [Vector.length_toList]; omega) (by omega))
      | (rw [Vector.toList_set]
         simp only [← Nat.add_assoc]
         exact take_min_set ‹_› (by omega) (by simp only [Vector.length_toList]; omega) (by omega)))
  -- the key is copied whole before the value is
  all_goals try simp_all [Range.toList, Nat.min_eq_right]
  -- a request whose lengths add up to its body is read whole
  all_goals
    try refine ⟨by omega, by omega, by omega, ?_⟩
    try rw [if_neg (by omega)]
    rw [Request.spec]
    simp_all [List.map_take, List.map_drop]
    exact (List.take_of_length_le (by simp; omega)).symm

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

/-- A reply of the store to a request: its status and a value. This is data. -/
public structure Reply where
  /-- the status of the response -/
  status : UInt8
  /-- the length of the value -/
  vlen : usize
  /-- the value, in its first `vlen` bytes -/
  val : Arr UInt8 valMax
  deriving Data

/-- The length of a reply's value fits its buffer. -/
public abbrev Reply.Bounds (rep : Reply) : Prop := rep.vlen ≤ valMax

-- the proof of `putResp` reads the encoding of a response as the encodings of its fields
attribute [local grind =] encodeResp in
mp def putResp (w : &mut Writer UInt8) (status : UInt8) (id : UInt64) (val : &[UInt8])
    requires id < 2 ^ 32 ∧ val.len ≤ valMax ∧ w.pos + 9 + val.len ≤ w.end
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
public mp def respond (tx : &mut Arr UInt8 64) (status : UInt8) (id : UInt64) (val : &Arr UInt8 valMax)
    (vlen : usize) requires id < 2 ^ 32 ∧ vlen ≤ valMax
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
