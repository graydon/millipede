module

public import Millipede.Examples.Lru.LruModel
public import Millipede.Lib.Bytes

/-!
# The model of a key-value server

This module states what the key-value server of `KvServer` answers, as plain Lean over lists. The
store is an LRU model of `LruModel` keyed by the 64-bit FNV-1a hash of a key, `fnv`, and each entry
binds the hash to the key that took it and the key's value, or to nothing once the key is deleted.
`Model` holds those entries and the count of requests received, which a request for statistics
reports.

The model is the store as the code builds it, collisions included. Two keys with one hash share an
entry: a put of either key gives the entry to that key, and a get or a delete of the other key finds
the entry bound to a different key and answers that it is missing, without moving it. A delete
leaves the entry in place, unbound, so it still counts as used and is evicted in its turn.

`Spec.serve` answers one request: it counts the request, refuses a malformed one, and otherwise
reads, writes or deletes through `getAt`, `putAt` and `delAt`, or reports the statistics. Requests
reach the server as frames of a 16-bit length and a body, and `decode` reads a body as a request.
`Input.feed` follows the bytes of a stream frame by frame, keeping at most 64 bytes of a body, which
is all the server reads; `split` gives the frames of a stream, and `serveFrame` answers one frame. `run` and `runFrames`
answer lists of requests and of frames in order. `basic_answers` and `lru_answers` check the model
by `decide` on two cases of the corpus of `scripts/examples/kv`, with the responses of
`reference.py kv`.
-/

@[expose] public section

namespace Millipede.Examples.Kv.Spec

open Millipede.Lib Millipede.Examples.Lru

/-! ## Keys and their hash -/

/-- The offset basis of the 64-bit FNV-1a hash. -/
def fnvBasis : Nat := 14695981039346656037

/-- The prime of the 64-bit FNV-1a hash. -/
def fnvPrime : Nat := 1099511628211

/-- One step of FNV-1a: the hash so far with the byte `b` mixed in, modulo `2^64`. -/
def fnvStep (h b : Nat) : Nat := (h ^^^ b) * fnvPrime % 2 ^ 64

/-- The 64-bit FNV-1a hash of a key's bytes. -/
def fnv (key : List Nat) : Nat := key.foldl fnvStep fnvBasis

/-- The hash of a key with one more byte mixes the byte into the key's hash. -/
theorem fnv_append (key : List Nat) (b : Nat) : fnv (key ++ [b]) = fnvStep (fnv key) b := by
  rw [fnv, fnv, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Requests and responses -/

/-- A request as the model reads it. This is proof-only data. -/
structure Request where
  /-- what the request asks: 1 get, 2 put, 3 delete, 4 statistics, 5 quit -/
  op : Nat
  /-- the request's identifier, which the response echoes -/
  id : Nat
  /-- the key's bytes -/
  key : List Nat
  /-- the value's bytes -/
  val : List Nat

/-- A response as the model gives it. This is proof-only data. -/
structure Response where
  /-- the status -/
  status : Nat
  /-- the identifier of the request answered -/
  id : Nat
  /-- the value's bytes -/
  val : List Nat

namespace Status

/-- The status of a request that succeeded. -/
abbrev ok : Nat := 0
/-- The status of a request for a key the store does not bind. -/
abbrev missing : Nat := 1
/-- The status of a malformed request. -/
abbrev bad : Nat := 2
/-- The status of a frame longer than the server reads. -/
abbrev tooLarge : Nat := 3

end Status

/-! ## The store -/

/-- What an entry of the store binds its hash to: the key that took the entry and the key's value,
or nothing once the key is deleted. -/
abbrev Binding := Option (List Nat × List Nat)

/-- The model of the server: its store and its count of requests. This is proof-only data. -/
structure Model where
  /-- the entries by hash, from the least recently used to the most -/
  entries : Lru.Model Binding
  /-- the requests received, a count that stops at `countMax` -/
  served : Nat

/-- The count at which the server stops counting requests. -/
def countMax : Nat := 1000000000

/-- The model after it receives one more request, which it counts. -/
def Model.receive (m : Model) : Model :=
  { m with served := if m.served < countMax then m.served + 1 else m.served }

/-- What an operation on the entries gives: the entries after it, and its status and value. This is
proof-only data. -/
structure Access where
  /-- the entries after the operation -/
  entries : Lru.Model Binding
  /-- the status it answers -/
  status : Nat
  /-- the value it answers -/
  val : List Nat

/-- Read key `k`, of hash `h`: an entry that binds the key answers its value and becomes the most
recently used, and anything else answers that the key is missing and changes nothing. -/
def getAt (m : Lru.Model Binding) (h : Nat) (k : List Nat) : Access :=
  match m.lookup h with
  | some (some (k', v)) =>
    if k' = k then ⟨(m.get h).after, Status.ok, v⟩ else ⟨m, Status.missing, []⟩
  | _ => ⟨m, Status.missing, []⟩

/-- Bind key `k`, of hash `h`, to the value `v`, as the most recently used entry. -/
def putAt (m : Lru.Model Binding) (h : Nat) (k v : List Nat) : Lru.Model Binding :=
  m.put h (some (k, v))

/-- Delete key `k`, of hash `h`: an entry that binds the key loses its binding and keeps its place,
and anything else answers that the key is missing and changes nothing. -/
def delAt (m : Lru.Model Binding) (h : Nat) (k : List Nat) : Access :=
  match m.lookup h with
  | some (some (k', _)) =>
    if k' = k then ⟨m.map fun e => if e.1 = h then (h, none) else e, Status.ok, []⟩
    else ⟨m, Status.missing, []⟩
  | _ => ⟨m, Status.missing, []⟩

/-- What a request gives: the model after it and the response. This is proof-only data. -/
structure Served where
  /-- the model after the request -/
  after : Model
  /-- the response -/
  response : Response

/-- Answer the request `q` in a model that has counted it. A request for statistics or to quit has
neither key nor value, and statistics answer the count and the entries used, each in eight bytes.
Any other request has an opcode from 1 to 3 and a key of 1 to 16 bytes, and only a put has a value,
of at most 32 bytes. A malformed request is refused and changes nothing. -/
def Model.answer (m : Model) (q : Request) : Served :=
  let refuse : Served := ⟨m, ⟨Status.bad, q.id, []⟩⟩
  if q.op = 4 ∨ q.op = 5 then
    if q.key ≠ [] ∨ q.val ≠ [] then refuse
    else if q.op = 4 then
      ⟨m, ⟨Status.ok, q.id, (encodeBE 8 m.served ++ encodeBE 8 m.entries.length).map UInt8.toNat⟩⟩
    else ⟨m, ⟨Status.ok, q.id, []⟩⟩
  else if q.op = 0 ∨ 3 < q.op ∨ q.key = [] ∨ 16 < q.key.length ∨ (q.op ≠ 2 ∧ q.val ≠ []) ∨
      32 < q.val.length then refuse
  else if q.op = 1 then
    let read := getAt m.entries (fnv q.key) q.key
    ⟨{ m with entries := read.entries }, ⟨read.status, q.id, read.val⟩⟩
  else if q.op = 2 then
    ⟨{ m with entries := putAt m.entries (fnv q.key) q.key q.val }, ⟨Status.ok, q.id, []⟩⟩
  else
    let del := delAt m.entries (fnv q.key) q.key
    ⟨{ m with entries := del.entries }, ⟨del.status, q.id, []⟩⟩

/-- Serve the request `q`: count it and answer it. -/
def serve (m : Model) (q : Request) : Served := m.receive.answer q

/-! ## Frames -/

/-- The number whose bytes, most significant first, are `l`. -/
def num (l : List Nat) : Nat := l.foldl (fun acc b => acc * 256 + b) 0

/-- Read a frame's body as a request, or give the response that refuses it: a body shorter than
the header of nine bytes, or whose lengths are too long or do not add up to the body. The header is
the opcode, the identifier in four bytes and the lengths of the key and the value in two bytes each,
big-endian, and the key and the value follow it. -/
def decode (body : List Nat) : Except Response Request :=
  if body.length < 9 then .error ⟨Status.bad, 0, []⟩
  else
    let id := num ((body.drop 1).take 4)
    let klen := num ((body.drop 5).take 2)
    let vlen := num ((body.drop 7).take 2)
    if 16 < klen ∨ 32 < vlen ∨ body.length ≠ 9 + klen + vlen then .error ⟨Status.bad, id, []⟩
    else .ok ⟨body.headD 0, id, (body.drop 9).take klen, body.drop (9 + klen)⟩

/-- The longest body the server reads. -/
def frameMax : Nat := 64

/-- Answer a frame of `len` bytes whose first bytes, up to `frameMax`, are `kept`, in a model that
has counted it: a longer frame is refused as too large, so its other bytes never matter. -/
def Model.answerFrame (m : Model) (len : Nat) (kept : List Nat) : Served :=
  if frameMax < len then ⟨m, ⟨Status.tooLarge, 0, []⟩⟩
  else match decode kept with
    | .ok q => m.answer q
    | .error r => ⟨m, r⟩

/-- Serve a frame of `len` bytes whose first bytes, up to `frameMax`, are `kept`: count it and
answer it. -/
def Model.serveFrame (m : Model) (len : Nat) (kept : List Nat) : Served :=
  m.receive.answerFrame len kept

/-- Where a stream of requests is between bytes. This is proof-only data. -/
inductive Input where
  /-- between frames -/
  | idle
  /-- the first byte of a frame's length is read -/
  | lenHi (hi : Nat)
  /-- `left` bytes of a body of `len` are still to come, and `kept` holds its first bytes -/
  | body (len left : Nat) (kept : List Nat)

/-- Whether a stream is between frames. -/
def Input.isIdle : Input → Bool
  | .idle => true
  | _ => false

/-- What one more byte of a stream gives: a place within a frame, or a whole frame. This is
proof-only data. -/
inductive Fed where
  /-- the frame goes on -/
  | more (input : Input)
  /-- the frame of `len` bytes ends, and its first bytes are `kept` -/
  | frame (len : Nat) (kept : List Nat)

/-- Read the byte `c` of a stream: the two bytes of a length, then that many bytes of body, of which
the first `frameMax` are kept. -/
def Input.feed (c : Nat) : Input → Fed
  | .idle => .more (.lenHi c)
  | .lenHi hi =>
    if hi * 256 + c = 0 then .frame 0 [] else .more (.body (hi * 256 + c) (hi * 256 + c) [])
  | .body len left kept =>
    if left ≤ 1 then .frame len (if kept.length < frameMax then kept ++ [c] else kept)
    else .more (.body len (left - 1) (if kept.length < frameMax then kept ++ [c] else kept))

/-- A frame read from a stream: its length and its first bytes. This is proof-only data. -/
structure Frame where
  /-- the length of the body -/
  len : Nat
  /-- the first bytes of the body, up to `frameMax` -/
  kept : List Nat

/-- The frames of a stream so far and where the stream is. This is proof-only data. -/
structure Split where
  /-- the frames read whole, in order -/
  frames : List Frame
  /-- where the stream is after them -/
  input : Input

/-- Read one more byte into a split stream. -/
def Split.feed (s : Split) (c : Nat) : Split :=
  match s.input.feed c with
  | .more input => ⟨s.frames, input⟩
  | .frame len kept => ⟨s.frames ++ [⟨len, kept⟩], .idle⟩

/-- The frames of a stream of bytes, and where it ends. -/
def split (bytes : List Nat) : Split := bytes.foldl Split.feed ⟨[], .idle⟩

/-! ## Runs -/

/-- What a list of requests gives: the response to each, and the model after the last. This is
proof-only data. -/
structure Run where
  /-- the response to each request, in order -/
  responses : List Response
  /-- the model after the last request -/
  after : Model

/-- Answer a list of requests with `step`, in order. -/
def runWith {α : Type} (step : Model → α → Served) (m : Model) : List α → Run
  | [] => ⟨[], m⟩
  | x :: xs =>
    ⟨(step m x).response :: (runWith step (step m x).after xs).responses,
      (runWith step (step m x).after xs).after⟩

/-- Serve a list of requests in order. -/
def run (m : Model) (qs : List Request) : Run := runWith serve m qs

/-- Serve a list of frames in order. -/
def runFrames (m : Model) (fs : List Frame) : Run :=
  runWith (fun m f => m.serveFrame f.len f.kept) m fs

/-- Answering two lists in turn answers their concatenation. -/
theorem runWith_append {α : Type} (step : Model → α → Served) (m : Model) (xs ys : List α) :
    runWith step m (xs ++ ys) = ⟨(runWith step m xs).responses ++
      (runWith step (runWith step m xs).after ys).responses,
      (runWith step (runWith step m xs).after ys).after⟩ := by
  induction xs generalizing m <;> simp_all [runWith]

/-! ## Two cases of the corpus -/

/-- A frame of the body `b`. -/
def frameOf (b : List Nat) : List Nat := [b.length / 256, b.length % 256] ++ b

/-- A request's frame, as `corpus.py` writes it. -/
def req (op id : Nat) (key val : List Nat) : List Nat :=
  frameOf ([op] ++ (encodeBE 4 id ++ encodeBE 2 key.length ++ encodeBE 2 val.length).map UInt8.toNat ++
    key ++ val)

/-- The bytes of `alpha`. -/
def alpha : List Nat := [97, 108, 112, 104, 97]

/-- The case `basic` of the corpus: put, get, delete and statistics of one key, then a quit, and a
get that the server never reads, because it exits after the quit. -/
def basicStream : List Nat :=
  req 2 1 alpha [111, 110, 101] ++ req 1 2 alpha [] ++ req 1 3 [98, 101, 116, 97] [] ++
    req 3 4 alpha [] ++ req 1 5 alpha [] ++ req 3 6 alpha [] ++ req 2 7 alpha [116, 119, 111] ++
    req 1 8 alpha [] ++ req 4 9 [] [] ++ req 5 10 [] [] ++ req 1 11 alpha []

/-- The responses of `reference.py kv` to the case `basic`, each a status, an identifier and a
value: the value read, `one` and `two`, and the statistics of nine requests and one entry used, which
the deleted key still holds until the second put binds it again. -/
theorem basic_answers :
    ((runFrames ⟨[], 0⟩ (split basicStream).frames).responses.take 10).map
      (fun r => (r.status, r.id, r.val)) =
    [(0, 1, []), (0, 2, [111, 110, 101]), (1, 3, []), (0, 4, []), (1, 5, []), (1, 6, []),
      (0, 7, []), (0, 8, [116, 119, 111]),
      (0, 9, [0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 1]), (0, 10, [])] := by
  decide +kernel

/-- The digits of a number below 100, in decimal. -/
def decimal (i : Nat) : List Nat := if i < 10 then [48 + i] else [48 + i / 10, 48 + i % 10]

/-- The key of the case `lru`: `k` and the number in decimal. -/
def kKey (i : Nat) : List Nat := 107 :: decimal i

/-- The value of the case `lru`: `v` and the number in decimal. -/
def vVal (i : Nat) : List Nat := 118 :: decimal i

/-- The case `lru` of the corpus: sixteen puts fill the store, a get makes the first key the most
recently used, and two new keys then evict the second and the fourth. -/
def lruStream : List Nat :=
  ((List.range 16).map fun i => req 2 i (kKey i) (vVal i)).flatten ++ req 1 50 (kKey 0) [] ++
    req 2 51 [110, 101, 119] [110] ++ req 1 52 (kKey 0) [] ++ req 1 53 (kKey 1) [] ++
    req 2 54 (kKey 2) [97, 103, 97, 105, 110] ++ req 2 55 [111, 116, 104, 101, 114] [111] ++
    req 1 56 (kKey 2) [] ++ req 1 57 (kKey 3) [] ++ req 4 58 [] []

/-- The responses of `reference.py kv` to the case `lru` after the sixteen puts: `k0` is read
twice, `k1` was evicted by `new`, `k2` reads `again`, `k3` was evicted by `other`, and the
statistics count 25 requests and 16 entries. -/
theorem lru_answers :
    ((runFrames ⟨[], 0⟩ (split lruStream).frames).responses.drop 16).map
      (fun r => (r.status, r.id, r.val)) =
    [(0, 50, [118, 48]), (0, 51, []), (0, 52, [118, 48]), (1, 53, []), (0, 54, []), (0, 55, []),
      (0, 56, [97, 103, 97, 105, 110]), (1, 57, []),
      (0, 58, [0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 16])] := by
  decide +kernel

end Millipede.Examples.Kv.Spec
