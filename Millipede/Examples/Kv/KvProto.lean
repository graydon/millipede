module

public import Millipede.Lib.Bytes
public import Millipede.Lib.Parser
public import Millipede.Lib.Codec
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

`parse` reads a request's body through a `Reader UInt8` using `Codec.readU8`, `Codec.readBE4`,
`Codec.readBE2`, `takeReader`, and `Codec.copyToSlice`, specified against the pure parser
`parseHeaderSpec` over `Millipede.Lib.Parser`, and checks that the lengths the header gives add up
to the body. Its contract is the model's `decode`: the request it reads, or the status and
identifier of the refusal. `respond` writes a response through a `Writer UInt8` using
`Codec.writeBE2`, `Codec.writeU8`, `Codec.writeBE4`, and `Codec.writeBytes`, and its contract is
the response's encoding, `encodeRespBytes`, built from `Parser.fmtBE` and `Parser.fmtU8`.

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

open Millipede Millipede.Lib

/-! ## The world -/

mp extern c "mp_readbyte"readByte (fd : UInt64) effects [stdio.in] stack 32 cost 64 ensures
  result ≤ 256 : UInt64

mp extern c "mp_putbyte"putByte (b : UInt8) effects [stdio.out] stack 32 cost 64 : UInt64

mp extern syscall 60 exit (status : UInt64) effects [proc] : UInt64

/-- The descriptor of standard input. -/
public abbrev stdinFd : UInt64 :=
  0

/-- What `readByte` gives at the end of input, one more than the largest byte. -/
public abbrev endOfInput : UInt64 :=
  256

/-- The bytes of the buffer a frame is read into or written from. -/
public abbrev bufLen : Nat :=
  64

/-- The name of the C function that reads a byte. -/
public abbrev readName : ExternName :=
  .cfn "mp_readbyte"

/-- The name of the C function that writes a byte. -/
public abbrev putName : ExternName :=
  .cfn "mp_putbyte"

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
  deriving @[expose]DecidableEq

/-- The phase after the server reads a byte, or `256` at the end of input. -/
@[expose]
public def Phase.read (c : Nat) : Phase → Option Phase
  | .idle => if c < 256 then some (.lenHi c) else if c = 256 then some .closed else none
  | .lenHi hi =>
    if c < 256 then (if hi * 256 + c = 0 then some .owed else some (.body (hi * 256 + c)))
    else if c = 256 then some .closed else none
  | .body left =>
    if c < 256 then (if left ≤ 1 then some .owed else some (.body (left - 1)))
    else if c = 256 then some .closed else none
  | _ => none

/-- The phase after the server writes the byte `b`. -/
@[expose]
public def Phase.write (b : Nat) : Phase → Option Phase
  | .owed => if b < 256 then some (.outHi b) else none
  | .outHi hi =>
    if b < 256 then (if hi * 256 + b = 0 then some .idle else some (.outBody (hi * 256 + b)))
    else none
  | .outBody left =>
    if b < 256 then (if left ≤ 1 then some .idle else some (.outBody (left - 1))) else none
  | _ => none

/-- The phases between frames and after the close, where the server may exit. -/
@[expose]
public def Phase.exits : Phase → Bool
  | .idle | .closed => true
  | _ => false

/-- The protocol between the server and a client, as a monitor over the messages between them: the
server owes the client a greeting, a response frame, before the client sends anything; a byte to
the server moves the monitor as a read of the server does, and a byte to the client as a write. The
client may hang up at any point and the server only between frames or after the end of its input.
A party may see the end of its input wherever it reads, because the other party may fail, and the
server reads it as the client's close. -/
@[expose]
public def kvGlobal : Trace.Monitor Phase (Trace.Msg Trace.Chunk) where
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
@[expose]
public def kvPort (e : Event) : Option (List (Trace.Port Trace.Chunk)) :=
  if e.call.name = readName then
    if e.answer.result % 2 ^ 64 < 256 then some [.recv (.byte (e.answer.result % 2 ^ 64))]
    else if e.answer.result % 2 ^ 64 = 256 then some [.recv .eof] else none
  else
    if e.call.name = putName then
      if e.call.args.length = 1 then some [.send (.byte (e.call.args.headD 0))] else none
    else if e.call.name = .syscall 60 then some [.send .close] else none

/-- The server's protocol, the server's projection of `kvGlobal`: the server owes the client a
greeting before it reads anything; a read moves the monitor by the byte read, a write by the byte
written, and an exit is allowed only between frames or after the close. -/
@[expose]
public def protocol : Trace.Monitor Phase :=
  kvGlobal.project kvPort .server

/-- The client's protocol, the client's projection of `kvGlobal`: the client reads the greeting,
then writes each request and reads its response; it may see the end of its input wherever it reads
and exit at any point. -/
@[expose]
public def clientProtocol : Trace.Monitor Phase :=
  kvGlobal.project kvPort .client

/-! ## Requests -/

/-- The bytes of a request's header: the opcode, the identifier and the two lengths. -/
public abbrev headerLen : Nat :=
  9

/-- The longest key a request holds, in bytes. -/
public abbrev keyMax : Nat :=
  16

/-- The longest value a request or a response holds, in bytes. -/
public abbrev valMax : Nat :=
  32

/-- The opcode of a request that reads a key. -/
public abbrev opGet : UInt8 :=
  1

/-- The opcode of a request that binds a key to a value. -/
public abbrev opPut : UInt8 :=
  2

/-- The opcode of a request that deletes a key. -/
public abbrev opDel : UInt8 :=
  3

/-- The opcode of a request for the server's statistics. -/
public abbrev opStats : UInt8 :=
  4

/-- The opcode of a request that ends the session. -/
public abbrev opQuit : UInt8 :=
  5

/-- The decoded header of a request. This is data. -/
public structure ReqHeader where
  /-- what the request asks: `opGet`, `opPut`, `opDel`, `opStats` or `opQuit` -/
  op : UInt8
  /-- the request's identifier, which the response echoes -/
  id : UInt64
  /-- the length of the key -/
  klen : UInt64
  /-- the length of the value -/
  vlen : UInt64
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
@[expose]
public def Request.spec (q : Request) : Spec.Request :=
  ⟨q.op.toNat, q.id.toNat, (q.key.toList.take q.klen).map UInt8.toNat,
    (q.val.toList.take q.vlen).map UInt8.toNat⟩

/-- The status of a response: the request succeeded. -/
public abbrev statusOk : UInt8 :=
  0

/-- The status of a response: the key has no value. -/
public abbrev statusMissing : UInt8 :=
  1

/-- The status of a response: the request is malformed. -/
public abbrev statusBad : UInt8 :=
  2

/-- The status of a response: the request's frame is longer than the server reads. -/
public abbrev statusTooLarge : UInt8 :=
  3

/-- A list of at least nine elements is its first nine and the rest. -/
theorem cons9 {α : Type} {l : List α} (h : 9 ≤ l.length) :
    l = l[0] :: l[1] :: l[2] :: l[3] :: l[4] :: l[5] :: l[6] :: l[7] :: l[8] :: l.drop 9 := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

/-- What `Spec.decode` reads from a body of at least nine bytes, by the fields of its header. -/
theorem decode_map {l : List UInt8} (h : 9 ≤ l.length) :
    Spec.decode (l.map UInt8.toNat) =
      if
          16 < decodeBE [l[5], l[6]] ∨
            32 < decodeBE [l[7], l[8]] ∨
            l.length ≠ 9 + decodeBE [l[5], l[6]] + decodeBE [l[7], l[8]] then
        .error ⟨Spec.Status.bad, decodeBE [l[1], l[2], l[3], l[4]], []⟩
      else
        .ok
          ⟨l[0].toNat, decodeBE [l[1], l[2], l[3], l[4]],
            ((l.drop 9).take (decodeBE [l[5], l[6]])).map UInt8.toNat,
            (l.drop (9 + decodeBE [l[5], l[6]])).map UInt8.toNat⟩ := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _,
    _ =>
    simp only [Spec.decode, Spec.num, decodeBE]
    simp; omega

/-- Every answer allowed by `readByte.Assumption` is at most `endOfInput`. -/
public theorem readByte_assumption_le {ctx : Millipede.Core.Ctx} {w : Millipede.World}
    {r : Millipede.Core.CallResult} {v : UInt64 × Millipede.World}
    (called :
      ctx.callExtern readName readByte.sig [Millipede.Data.toVal (0 : UInt64)] w = some r ∧
        (Millipede.Data.toVal v.1, ([] : List Millipede.Core.Val)) = (r.result, r.finals) ∧
        v.2 = r.world)
    {e : Millipede.Event} (he : v.2 = w ++ [e]) (ha : readByte.Assumption e) : v.1.toNat ≤ 256 := by
  have hp := Millipede.Effect.answers_of_called ⟨r, called⟩ e he ha 0 rfl
  simpa [readByte.Post, UInt64.le_iff_toNat_le, UInt64.reduceToNat] using hp

/-- Pure decoded fields of a request header. This is proof-only data. -/
private structure HeaderSpec where
  /-- the opcode byte -/
  op : UInt8
  /-- the request identifier -/
  id : Nat
  /-- the key length -/
  klen : Nat
  /-- the value length -/
  vlen : Nat

/-- Pure parser for a nine-byte request header over `Millipede.Lib.Parser`. -/
private def parseHeaderSpec : Parser.Parser HeaderSpec := do
  let op ← Parser.u8
  let id ← Parser.be4
  let klen ← Parser.be2
  let vlen ← Parser.be2
  pure ⟨op, id, klen, vlen⟩

private theorem parseHeaderSpec_eq_some {bs tail : List UInt8} {h : HeaderSpec}
    (hp : parseHeaderSpec bs = some (h, tail)) :
    ∃ (h9 : 9 ≤ bs.length),
      h.op = bs[0]'(by omega) ∧
        h.id = decodeBE [bs[1]'(by omega), bs[2]'(by omega), bs[3]'(by omega), bs[4]'(by omega)] ∧
        h.klen = decodeBE [bs[5]'(by omega), bs[6]'(by omega)] ∧
        h.vlen = decodeBE [bs[7]'(by omega), bs[8]'(by omega)] ∧ tail = bs.drop 9 := by
  cases bs with
  | nil => simp [parseHeaderSpec, Parser.bindP, Parser.u8] at hp
  | cons b0 rest =>
    cases rest with
    | nil =>
      simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.mapP, Parser.take] at hp
    | cons b1 rest =>
      cases rest with
      | nil =>
        simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.mapP, Parser.take] at hp
      | cons b2 rest =>
        cases rest with
        | nil =>
          simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.mapP,
            Parser.take] at hp
        | cons b3 rest =>
          cases rest with
          | nil =>
            simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.mapP,
              Parser.take] at hp
          | cons b4 rest =>
            cases rest with
            | nil =>
              simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.be2, Parser.mapP,
                Parser.take] at hp
            | cons b5 rest =>
              cases rest with
              | nil =>
                simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.be2, Parser.mapP,
                  Parser.take] at hp
              | cons b6 rest =>
                cases rest with
                | nil =>
                  simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.be2,
                    Parser.mapP, Parser.take] at hp
                | cons b7 rest =>
                  cases rest with
                  | nil =>
                    simp [parseHeaderSpec, Parser.bindP, Parser.u8, Parser.be4, Parser.be2,
                      Parser.mapP, Parser.take] at hp
                  | cons b8
                    tail' =>
                    simp only [parseHeaderSpec, Parser.bindP, Parser.pureP, Parser.u8, Parser.be4,
                      Parser.be2, Parser.mapP, Parser.take, List.length_cons,
                      show 4 ≤ tail'.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega,
                      show 2 ≤ tail'.length + 1 + 1 + 1 + 1 by omega,
                      show 2 ≤ tail'.length + 1 + 1 by omega, ↓reduceIte, List.take_succ_cons,
                      List.take_zero, List.drop_succ_cons, List.drop_zero, Option.some.injEq,
                      Prod.mk.injEq] at hp
                    rcases hp with ⟨rfl, rfl⟩
                    exact ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩

private theorem parseHeaderSpec_eq_none {bs : List UInt8} (hp : parseHeaderSpec bs = none) :
    bs.length < 9 := by
  by_cases h9 : 9 ≤ bs.length
  · rcases bs with _ |
      ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp at h9
    simp [parseHeaderSpec, Parser.bindP, Parser.pureP, Parser.u8, Parser.be4, Parser.be2,
      Parser.mapP, Parser.take] at hp
  · omega

-- Read the nine-byte request header from `r` using `Millipede.Lib.Codec`.
set_option mp.autoProve false in
private mp def parseHeader (r : &mut Reader UInt8) ensures
  (∀ hdr,
      result = ok hdr →
        parseHeaderSpec r.bytes =
            some (⟨hdr.op, hdr.id.toNat, hdr.klen.toNat, hdr.vlen.toNat⟩, r'.bytes) ∧
          hdr.id.toNat < 2 ^ 32 ∧ hdr.klen.toNat < 2 ^ 16 ∧ hdr.vlen.toNat < 2 ^ 16) ∧
    (result = err () → parseHeaderSpec r.bytes = none) :
  Result Unit ReqHeader := do
  let op :=
    try
      Codec.readU8 (&mut r)
  let id :=
    try
      Codec.readBE4 (&mut r)
  let klen :=
    try
      Codec.readBE2 (&mut r)
  let vlen :=
    try
      Codec.readBE2 (&mut r)
  return ok ⟨op, id, klen, vlen⟩

mp prove parseHeader by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      simp only [parseHeader.Pre, Window.start_lo, Window.start_hi, Nat.zero_add, sizeMax_eq,
        and_self, ↓reduceIte, Slice.toList_toVector] at *
  all_goals
    try (
        fail_if_success show parseHeader.Post _ _ _ _
        first
        | exact Codec.slice_le_max _
        | exact Codec.window_sub_bounds _ _
        | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
        | exact Codec.window_nested_sub_eq_bounds _ _ _ (by assumption) _
        | exact Codec.window_bounds_of_slice_eq _ (by assumption)
        | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
        | exact Codec.window_start_bounds_of_slice_eq _ (by assumption)
        | exact Codec.window_start_sub_bounds_of_slice_eq _ _ (by assumption)
        | (mp_split_hyps; omega))
  case post.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readU8.1.2 (by assumption)
    simp only [Window.rest] at h1 ⊢
    simp_all only [parseHeaderSpec, Parser.parser_bind, Parser.bindP]
  case post.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readU8.1.1 _ h_ok
    have h2 := h_readBE4.1.2 (by assumption)
    simp only [Window.rest] at h1 h2 ⊢
    simp_all only [parseHeaderSpec, Parser.parser_bind, Parser.bindP]
  case post.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readU8.1.1 _ h_ok
    have h2 := (h_readBE4.1.1 _ h_ok_2).1
    have h3 := h_readBE2.1.2 (by assumption)
    simp only [Window.rest] at h1 h2 h3 ⊢
    simp_all only [parseHeaderSpec, Parser.parser_bind, Parser.bindP]
  case post.ok.ok.ok.err =>
    refine ⟨(fun _ h => nomatch h), fun _ => ?_⟩
    have h1 := h_readU8.1.1 _ h_ok
    have h2 := (h_readBE4.1.1 _ h_ok_2).1
    have h3 := (h_readBE2.1.1 _ h_ok_3).1
    have h4 := h_readBE2_2.1.2 (by assumption)
    simp only [Window.rest] at h1 h2 h3 h4 ⊢
    simp_all only [parseHeaderSpec, Parser.parser_bind, Parser.bindP]
  case post.ok.ok.ok.ok =>
    refine ⟨fun hdr h => ?_, fun h => nomatch h⟩
    injection h with h'
    subst h'
    have h1 := h_readU8.1.1 _ h_ok
    obtain ⟨h2, hid⟩ := h_readBE4.1.1 _ h_ok_2
    obtain ⟨h3, hklt⟩ := h_readBE2.1.1 _ h_ok_3
    obtain ⟨h4, hvlt⟩ := h_readBE2_2.1.1 _ h_ok_4
    refine ⟨?_, hid, hklt, hvlt⟩
    simp only [Window.rest] at h1 h2 h3 h4 ⊢
    simp_all only [parseHeaderSpec, Parser.parser_bind, Parser.parser_pure, Parser.bindP,
      Parser.pureP]

private theorem header_rest_len {s : Slice UInt8} {w : Window 0 s.len} {r : Result PUnit ReqHeader}
    {b : Window w.lo w.hi} (_ : parseHeader.Post s w r b) (hhi : w.hi = s.toList.length) :
    (Window.rest s b).length = b.hi - b.lo := by
  have := b.inside
  simp only [Window.rest, List.length_take, List.length_drop]
  omega

private theorem parseHeader_win_ok {s : Slice UInt8} {w : Window 0 s.len}
    {r : Result PUnit ReqHeader} {b : Window w.lo w.hi} {m : Nat} (_ : parseHeader.Post s w r b)
    (hhi : w.hi = m) (hm : m ≤ sizeMax) : 0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ m ∧ m ≤ sizeMax :=
  ⟨Nat.zero_le _, b.inside.2.1, hhi ▸ b.inside.2.2.1, hm⟩

private theorem parseHeader_hi_le {s : Slice UInt8} {w : Window 0 s.len}
    {r : Result PUnit ReqHeader} {b : Window w.lo w.hi} (_ : parseHeader.Post s w r b) :
    b.hi ≤ w.hi :=
  b.inside.2.2.1

private theorem copyToSlice_win_ok {src dst : Slice UInt8} {w : Window 0 src.len}
    {r : Result PUnit Nat} {b : Window w.lo w.hi} {d : Vector UInt8 dst.len} {m : Nat}
    (_ : Codec.copyToSlice.Post src w dst r b d) (hhi : w.hi ≤ m) (hm : m ≤ sizeMax) :
    0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ m ∧ m ≤ sizeMax :=
  ⟨Nat.zero_le _, b.inside.2.1, Nat.le_trans b.inside.2.2.1 hhi, hm⟩

private theorem copy_err_false {src dst : Slice UInt8} {orig : List UInt8} {n lo hi : Nat}
    {w : Window lo hi} (hdst : dst.toList = orig) (horig : orig.length = n) (hwle : w.hi - w.lo ≤ n)
    (herr : dst.len < (Window.rest src w).length) : False := by
  simp only [Slice.len, hdst, horig, Window.rest, List.length_take, List.length_drop] at herr
  omega

private theorem copy_key_eq {f src dst dst' : List UInt8} {a k v : Nat}
    (htail : (f.drop a).take (k + v) = f.drop 9)
    (hsrc : if a = 0 ∧ k = f.length then src = f else src = (f.drop a).take k) (hdst : dst' = dst)
    (hblen : f.length - 9 = k + v) (hcopy : dst.take (min k src.length) = src.take k) :
    ((f.map UInt8.toNat).drop 9).take k = (dst'.map UInt8.toNat).take k := by
  subst hdst
  have hs : src = (f.drop a).take k := by
    split at hsrc
    · simp_all
    · exact hsrc
  have h1 : src.take k = (f.drop 9).take k := by
    rw [hs, List.take_take, Nat.min_self,
      show (f.drop a).take k = ((f.drop a).take (k + v)).take k by
        rw [List.take_take, Nat.min_eq_left (by omega)],
      htail]
  have hlen : k ≤ src.length := by
    have := congrArg List.length h1
    simp only [List.length_take, List.length_drop] at this
    omega
  rw [Nat.min_eq_left hlen, h1] at hcopy
  simpa only [List.map_take, List.map_drop] using (congrArg (List.map UInt8.toNat) hcopy).symm

private theorem copy_val_eq {f dst dst' : List UInt8} {a k v : Nat}
    (htail : (f.drop a).take (k + v) = f.drop 9) (hdst : dst' = dst) (hblen : f.length - 9 = k + v)
    (hcopy : dst.take (min v (f.length - (a + k))) = (f.drop (a + k)).take v) :
    (f.map UInt8.toNat).drop (9 + k) = (dst'.map UInt8.toNat).take v := by
  subst hdst
  have h1 : (f.drop (a + k)).take v = f.drop (9 + k) := by
    rw [show v = k + v - k by omega, ← List.drop_drop, ← List.drop_take, htail, List.drop_drop]
  have hlen_r : f.length - (a + k) ≥ v := by
    have := congrArg List.length htail
    simp only [List.length_take, List.length_drop] at this
    omega
  rw [Nat.min_eq_left hlen_r, h1] at hcopy
  simpa only [List.map_take, List.map_drop] using (congrArg (List.map UInt8.toNat) hcopy).symm

-- Read the request in the body `f` into `q`, and give `statusOk`, or `statusBad` when the body is
-- shorter than a header, the key or the value is longer than its buffer, or the lengths of the
-- header do not add up to the body; a body shorter than a header leaves the identifier 0. The
-- request read, or the refusal, is the one `Spec.decode` reads.
set_option mp.autoProve false in
public mp def parse (f : &[UInt8]) (q : &mut Request) requires
  q.klen ≤ keyMax ∧ q.vlen ≤ valMax ensures
  q'.klen ≤ keyMax ∧
    q'.vlen ≤ valMax ∧
    q'.id.toNat < 2 ^ 32 ∧
    Spec.decode (f.toList.map UInt8.toNat) =
      if result = 0 then .ok q'.spec else .error ⟨result, q'.id.toNat, []⟩ :
  UInt8 := do
  let mut c := f.reader
  q.id := 0
  match parseHeader (&mut c) with
  | err _ =>
    return statusBad
  | ok h =>
    let k := h.klen.toUsize
    let v := h.vlen.toUsize
    q.op := h.op
    q.id := h.id
    if k > keyMax then
      return statusBad
    if v > valMax then
      return statusBad
    if c.len != k + v then
      return statusBad
    q.klen := k
    q.vlen := v
    let mut kr := c.takeReader k
    match Codec.copyToSlice (&mut kr) (&mut q.key) with
    | err _ =>
      return statusBad
    | ok _ =>
      match Codec.copyToSlice (&mut c) (&mut q.val) with
      | err _ =>
        return statusBad
      | ok _ =>
        return statusOk

mp prove parse by
  mp_vcgen
  all_goals try exact trivial
  all_goals try simp only [parse.Pre, parse.Post] at *
  all_goals
    try
      simp only [Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
        Nat.zero_add, Nat.add_zero, Nat.sub_zero, Scalar.toNat, Scalar.bound, id_eq, bne_iff_ne,
        ne_eq, Bool.or_eq_true, not_or, not_lt, decide_eq_true_eq, sizeMax_eq, UInt64.reduceToNat,
        and_self, ↓reduceIte] at *
  all_goals
    try (
        fail_if_success show _ ≤ 16 ∧ _
        first
        | exact Codec.slice_bounds_self _
        | exact Codec.slice_bounds_zero_self _
        | exact Codec.slice_le_max _
        | exact Codec.window_sub_bounds _ _
        | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
        | exact Codec.window_bounds_of_slice_eq _ (by assumption)
        | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
        | exact Codec.window_bounds_of_vec_eq _ _ (by assumption)
        | exact Codec.window_sub_bounds_of_vec_eq _ _ _ (by assumption)
        | exact Codec.slice_len_eq_vec _ (by assumption)
        | exact Codec.slice_ofVector_bounds _ (by assumption)
        | exact Codec.slice_sub_witness_simp _ _ _ (by omega)
        | exact Codec.take_reader_bounds _ _ (by omega) (by assumption) rfl rfl
        | exact Codec.take_reader_sub_bounds _ _ _ (by omega) (by omega) (by assumption)
        | ( have := f.bounded
            simp only [sizeMax_eq] at *
            exact ⟨Nat.le_refl 0, Nat.zero_le _, Nat.le_refl _, this⟩)
        | ( simp only [Slice.toList_ofVector, Vector.length_toList]
            exact ⟨Nat.le_refl _, rfl⟩)
        | ( have := f.bounded
            try have := q.key.bounded
            try have := q.val.bounded
            simp only [sizeMax_eq] at *
            mp_split_hyps
            first
            | (refine ⟨by omega, by omega, by omega, by omega⟩)
            | (refine ⟨by omega, by omega⟩)
            | (exfalso; omega)
            | omega))
  all_goals
    try (
        fail_if_success show _ ≤ 16 ∧ _
        have := f.bounded
        try have := q.key.bounded
        try have := q.val.bounded
        simp only [sizeMax_eq] at *
        first
        |
          exact
            (show
                ∀ {s x : Slice UInt8} {n : Nat} (w : Window 0 s.toList.length),
                  (if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
                    else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo)) →
                    n ≤ w.hi - w.lo →
                    0 ≤ 0 ∧
                      0 ≤ w.lo + n - w.lo ∧
                      w.lo + n - w.lo ≤ x.toList.length ∧ x.toList.length ≤ 4294967295
                from by
                intro _ _ _ w ht hn
                exact Codec.take_reader_bounds w (by assumption) hn ht rfl rfl)
              _ (by assumption) (by omega)
        | (exfalso; mp_split_hyps; omega)
        | omega)
  case post.err =>
    have hlt := parseHeaderSpec_eq_none (h_parseHeader.2 (by assumption))
    simp only [Window.rest, List.length_take, List.length_drop] at hlt
    have hf : f.toList.length < 9 := by simp_all
    refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · simp
    · simp [Spec.decode, hf]
  case post.ok.then | post.ok.else.then |
    post.ok.else.else.then =>
    have hblen := header_rest_len h_parseHeader (by simp_all [Slice.len])
    obtain ⟨hps, hid, hklt, hvlt⟩ := h_parseHeader.1 _ h_ok
    obtain ⟨h9, hop, hid_eq, hk_eq, hv_eq, htail⟩ := parseHeaderSpec_eq_some hps
    simp only [Window.rest] at *
    have h9f : 9 ≤ f.toList.length := by
      simp only [List.length_take, List.length_drop] at h9
      simp_all
    have hlt_k : _ < 2 ^ 32 := Nat.lt_trans hklt (by decide)
    have hlt_v : _ < 2 ^ 32 := Nat.lt_trans hvlt (by decide)
    try simp only [Nat.mod_eq_of_lt hlt_k, Nat.mod_eq_of_lt hlt_v] at *
    have hlen_tail := congrArg List.length htail
    simp only [List.length_take, List.length_drop] at hlen_tail hblen
    refine ⟨by omega, by omega, hid, ?_⟩
    rw [decode_map h9f, if_pos]
    · simp_all
    · simp_all <;>
        first
        | (left; omega)
        | (right; left; omega)
        | (right; right; omega)
  case post.ok.else.else.else.err =>
    have herr := h_copyToSlice.1.2 (by assumption)
    exact (copy_err_false (by assumption) Vector.length_toList (by simp_all) herr).elim
  case post.ok.else.else.else.ok.err =>
    have herr := h_copyToSlice_2.1.2 (by assumption)
    simp only [true_and, and_self, ↓reduceIte, decide_eq_true_eq, Nat.not_lt, bne_iff_ne, ne_eq,
      Decidable.not_not] at *
    exact (copy_err_false (by assumption) Vector.length_toList (by omega) herr).elim
  case post.ok.else.else.else.ok.ok =>
    have hba := h_else_3
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hba
    have hv_sub : ∀ {a b k v : Nat}, b - a = k + v → b - (a + k) = v := by omega
    have _hvk := hv_sub hba
    have hblen := header_rest_len h_parseHeader (by simp_all [Slice.len])
    obtain ⟨hps, hid, hklt, hvlt⟩ := h_parseHeader.1 _ h_ok
    obtain ⟨h9, hop, hid_eq, hk_eq, hv_eq, htail⟩ := parseHeaderSpec_eq_some hps
    simp only [Window.rest] at *
    have hlt_k : _ < 2 ^ 32 := Nat.lt_trans hklt (by decide)
    have hlt_v : _ < 2 ^ 32 := Nat.lt_trans hvlt (by decide)
    try simp only [Nat.mod_eq_of_lt hlt_k, Nat.mod_eq_of_lt hlt_v] at *
    have hlen_c := congrArg List.length htail
    simp only [List.length_take, List.length_drop] at hlen_c hblen
    have h9f : 9 ≤ f.toList.length := by
      simp only [List.length_take, List.length_drop] at h9
      simp_all
    obtain ⟨hnk, _, hk_copy, _⟩ := h_copyToSlice.1.1 _ h_ok_2
    obtain ⟨hnv, _, hv_copy, _⟩ := h_copyToSlice_2.1.1 _ h_ok_3
    rw [hnk] at hk_copy
    rw [hnv] at hv_copy
    simp_all [List.getElem_take, List.take_of_length_le]
    rw [decode_map h9f, if_neg (by omega), Request.spec]
    simp only [Except.ok.injEq, Spec.Request.mk.injEq]
    refine ⟨by simp_all, by simp_all, ?_, ?_⟩
    · simp only [List.map_take, List.map_drop]
      exact copy_key_eq htail (by assumption) (by assumption) hblen hk_copy
    · simp only [List.map_take, List.map_drop]
      exact copy_val_eq htail (by assumption) hblen hv_copy
  all_goals
    first
    | (simp only [sizeMax_eq]; decide)
    | (simp_all [Slice.len, Slice.toList_ofVector, Vector.length_toList]; done)
    | ( exfalso
        obtain ⟨_, _, hklt, hvlt⟩ := h_parseHeader.1 _ h_ok
        simp only [sizeMax_eq] at *
        omega)
    | ( have := f.bounded
        try have := w.inside
        simp_all [sizeMax_eq] <;> omega)
    | exact parseHeader_win_ok h_parseHeader (by simp_all) f.bounded
    | ( have := parseHeader_hi_le h_parseHeader
        exact copyToSlice_win_ok h_copyToSlice_2 (by simp_all <;> omega) f.bounded)
    | exact copyToSlice_win_ok h_copyToSlice (by simp_all <;> omega) f.bounded
    | ( have := f.bounded
        simp_all [Nat.zero_add, Nat.add_sub_cancel_left, Nat.sub_zero, Slice.toList_toVector,
          and_self, ↓reduceIte]
        split at * <;>
          ( simp_all [List.length_take, List.length_drop]
            first
            | done
            | (and_intros <;> omega)))
    | ( have win_le_ok :
          ∀ {lo hi m : Nat} (u : Window lo hi),
            u.hi ≤ m → m ≤ sizeMax → 0 ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ m ∧ m ≤ sizeMax :=
          fun u h hm => ⟨Nat.zero_le _, u.inside.2.1, h, hm⟩
        have := f.bounded
        try have := parseHeader_hi_le h_parseHeader
        exact
          win_le_ok _ (by simp_all [Slice.toList_toVector] <;> omega)
            (by simp_all [Slice.toList_toVector] <;> omega))

/-! ## Responses -/

/-- The byte encoding of a response frame: its 16-bit length, status, 32-bit identifier,
16-bit value length, and value bytes. -/
@[expose]
public def encodeRespBytes (status : UInt8) (id : Nat) (val : List UInt8) : List UInt8 :=
  Parser.fmtBE 2 (7 + val.length) ++ Parser.fmtU8 status ++ Parser.fmtBE 4 id ++
    Parser.fmtBE 2 val.length ++
    val

/-- The encoding of a response frame as natural-number byte values. -/
@[expose]
public def encodeResp (status id : Nat) (val : List Nat) : List Nat :=
  (encodeRespBytes (UInt8.ofNat status) id (val.map UInt8.ofNat)).map UInt8.toNat

/-- Converting `encodeRespBytes` to natural-number byte values matches `encodeResp`. -/
public theorem encodeResp_bytes (status : UInt8) (id : Nat) (val : List UInt8) :
    (encodeRespBytes status id val).map UInt8.toNat =
      encodeResp status.toNat id (val.map UInt8.toNat) := by
  simp [encodeResp, List.map_map, Function.comp_def, UInt8.ofNat_toNat]

/-- A response frame is nine bytes and its value, which tells a caller where the position ends. -/
@[grind =]
public theorem length_encodeRespBytes (status : UInt8) (id : Nat) (val : List UInt8) :
    (encodeRespBytes status id val).length = 9 + val.length := by
  simp [encodeRespBytes, Parser.fmtU8]
  omega

/-- A response frame is nine bytes and its value, which tells a caller where the position ends. -/
@[grind =]
public theorem length_encodeResp (status id : Nat) (val : List Nat) :
    (encodeResp status id val).length = 9 + val.length := by
  simp [encodeResp, length_encodeRespBytes]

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
public abbrev Reply.Bounds (rep : Reply) : Prop :=
  rep.vlen ≤ valMax

-- Write a response frame using `Millipede.Lib.Codec` writers.
set_option mp.autoProve false in
mp def putResp (w : &mut Writer UInt8) (status : UInt8) (id : UInt64) (val : &[UInt8]) requires
  id < 2 ^ 32 ∧ val.len ≤ valMax ∧ w.pos + 9 + val.len ≤ w.end ensures
  w'.bytes = w.bytes ++ encodeRespBytes (UInt8.ofNat status) id val.toList ∧
    w'.pos = w.pos + 9 + val.len ∧ w'.end = w.end :
  Unit := do
  Codec.writeBE2 (&mut w) (7 + val.len.toUInt64)
  Codec.writeU8 (&mut w) status
  Codec.writeBE4 (&mut w) id
  Codec.writeBE2 (&mut w) val.len.toUInt64
  Codec.writeBytes (&mut w) val

mp prove putResp by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      simp only [putResp.Pre, Codec.writeBE2.Pre, Codec.writeBE2.Post, Codec.writeU8.Pre,
        Codec.writeU8.Post, Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeBytes.Pre,
        Codec.writeBytes.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len,
        Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Scalar.toNat,
        Scalar.bound, Nat.zero_add, Nat.add_zero, Nat.sub_zero, sizeMax_eq, UInt64.toNat_add,
        UInt64.toNat_ofNat', UInt64.reduceToNat, and_self, ↓reduceIte] at *
  all_goals
    try (
        fail_if_success show putResp.Post _ _ _ _ _ _ _ _
        first
        | exact Codec.slice_bounds_self _
        | exact Codec.slice_bounds_zero_self _
        | exact Codec.slice_le_max _
        | exact Codec.slice_len_eq_vec _ (by assumption)
        | exact Codec.slice_len_eq_pair (by assumption)
        | exact Codec.slice_ofVector_bounds _ (by assumption)
        | exact Codec.window_sub_bounds _ _
        | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
        | exact Codec.window_nested_sub_eq_bounds _ _ _ (by assumption) _
        | exact Codec.window_bounds_of_slice_eq _ (by assumption)
        | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
        | exact Codec.window_bounds_of_vec_eq _ _ (by assumption)
        | exact Codec.window_sub_bounds_of_vec_eq _ _ _ (by assumption)
        | exact Codec.window_start_bounds_of_slice_eq _ (by assumption)
        | exact Codec.window_start_sub_bounds_of_slice_eq _ _ (by assumption)
        | exact Codec.add_le_of_slice_eq (by assumption) (by omega)
        | ( mp_split_hyps
            first
            | ( refine ⟨?_, ?_⟩
                · have := val.bounded; simp only [sizeMax_eq] at *; omega
                · omega)
            | (exfalso; have := val.bounded; simp only [sizeMax_eq] at *; omega)
            | (have := w_data.bounded; simp only [sizeMax_eq] at *; omega)
            | (have := val.bounded; simp only [sizeMax_eq] at *; omega)
            | omega))
  all_goals
    try (
        fail_if_success show putResp.Post _ _ _ _ _ _ _ _
        exact ⟨Nat.le_refl _, by rw [show _ = _ from by assumption, Vector.length_toList]⟩)
  all_goals
    try (
        fail_if_success show putResp.Post _ _ _ _ _ _ _ _
        have hb := Window.inside ‹Window 0 w_data.toList.length›
        have hlen : _ = w_data.toList.length := by
          simpa [Vector.length_toList] using congrArg List.length (by assumption : _ = _)
        simp only [sizeMax_eq] at hb
        exact ⟨hb.1, hb.2.1, by omega, by omega⟩)
  all_goals
    try (
        fail_if_success show putResp.Post _ _ _ _ _ _ _ _
        simp only [putResp.Pre, valMax] at *
        have hv : val.toList.length < 2 ^ 64 := by omega
        have h7v : 7 + val.toList.length < 2 ^ 64 := by omega
        exact
          ⟨by
            simp [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt h7v]; omega, by omega⟩)
  case post =>
    have ⟨⟨_, _, _⟩, _⟩ := h_writeBE2
    have ⟨⟨_, _, _⟩, _⟩ := h_writeU8
    have ⟨⟨_, _, _⟩, _⟩ := h_writeBE4
    have ⟨⟨_, _, _⟩, _⟩ := h_writeBE2_2
    have ⟨⟨_, _, _⟩, _⟩ := h_writeBytes
    have hv : val.toList.length < 2 ^ 64 := by omega
    have h7v : 7 + val.toList.length < 2 ^ 64 := by omega
    simp only [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt h7v, UInt8.ofNat_toNat] at *
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [encodeRespBytes, Parser.fmtU8, List.append_assoc, written] at *
      simp_all
    · simp only [Window.pos, Slice.len] at *
      simp_all
    · simp_all
    · simp_all

/-- The first byte of a response's buffer is in it. A public statement names this proof rather than
one the elaborator makes, which would be private to this module. -/
public theorem idx0 : 0 < 64 := by decide

/-- The second byte of a response's buffer is in it. -/
public theorem idx1 : 1 < 64 := by decide

/-- The response `respond` writes is a frame: its first two bytes give the length of the rest. -/
public theorem framed_of_written {tx : Arr UInt8 64} {n : Nat} {status : UInt8} {id : Nat}
    {val : List UInt8} (hw : written tx.toList n = encodeRespBytes status id val)
    (hn : n = 9 + val.length) : (tx[0]'idx0).toNat * 256 + (tx[1]'idx1).toNat + 2 = n := by
  have hlen := congrArg List.length hw
  simp only [written, List.length_take, Vector.length_toList, length_encodeRespBytes, hn] at hlen
  have h0 := congrArg (·[0]?) hw
  have h1 := congrArg (·[1]?) hw
  simp only [written, encodeRespBytes, Parser.fmtBE, Parser.fmtU8, encodeBE, List.getElem?_take,
    List.cons_append, List.nil_append, Vector.getElem?_toList, idx0, idx1, getElem?_pos,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, hn,
    show 0 < 9 + val.length by omega, show 1 < 9 + val.length by omega, ↓reduceIte] at h0 h1
  rw [h0, h1]
  simp only [UInt8.toNat_ofNat']
  omega

-- Write the response of status `status` and value the first `vlen` bytes of `val` to the request
-- of identifier `id` at the start of `tx`, and give its length.
set_option mp.autoProve false in
public mp def respond (tx : &mut Arr UInt8 64) (status : UInt8) (id : UInt64)
  (val : &Arr UInt8 valMax) (vlen : usize) requires id < 2 ^ 32 ∧ vlen ≤ valMax ensures
  result = 9 + vlen ∧
    written tx'.toList result = encodeRespBytes (UInt8.ofNat status) id (val.toList.take vlen) ∧
    (tx'[0]'idx0).toNat * 256 + (tx'[1]'idx1).toNat + 2 = result :
  usize := do
  let mut w := tx.writer
  putResp (&mut w) status id (&val[0...<vlen])
  return w.pos

mp prove respond by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      simp only [respond.Pre, putResp.Pre, putResp.Post, Window.pos, Window.end, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.sub_zero, sizeMax_eq,
        and_self, ↓reduceIte] at *
  all_goals
    try (
        fail_if_success show respond.Post _ _ _ _ _ _ _
        mp_split_hyps
        first
        | decide
        | (exact ⟨Nat.le_refl _, by simp_all⟩)
        | (simp only [Slice.toList_ofVector, Vector.length_toList]; exact ⟨Nat.le_refl _, rfl⟩)
        | (exfalso; omega)
        | (simp_all; omega)
        | (split at * <;> simp_all [List.length_take] <;> omega)
        | (refine ⟨by omega, ?_, ?_⟩ <;> (simp_all; try omega))
        | omega)
  case post =>
    simp only [respond.Post]
    obtain ⟨⟨hbytes, hpos, _⟩, _⟩ := h_putResp
    have hx : x.toList = val.toList.take vlen := by
      split at * <;> simp_all [List.drop_zero, List.take_of_length_le]
    rw [hx] at hbytes hpos
    have hlen : (val.toList.take vlen).length = vlen := by
      rw [List.length_take, Vector.length_toList, Nat.min_eq_left (by omega)]
    refine ⟨by simp_all, ?_, ?_⟩
    · simp_all [written, List.take_zero, List.nil_append, UInt8.ofNat_toNat]
    · apply framed_of_written (status := status) (id := id.toNat) (val := val.toList.take vlen)
      · simp_all [written, List.take_zero, List.nil_append, UInt8.ofNat_toNat]
      · rw [List.length_take, Vector.length_toList]; omega

end Millipede.Examples.Kv

mp unit
