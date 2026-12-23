module

public import Millipede.Examples.Kv.KvStore
public import Millipede.Examples.Kv.KvWire
public import Millipede.Lib.Mono
public import Millipede.Link.Traces

/-!
# A key-value server that conforms to its protocol

`kv` serves the protocol of `KvProto` over standard input and output, with the store of `KvStore`.
Its `init` sets the configuration, empties the store and owes the client a greeting, a response
frame of identifier 0 whose value is `kv1`, and writes its first byte. Each step then runs four
loop iterations, each performing one byte of I/O: it writes the next byte of a response while
one is pending, and otherwise reads the next byte of a request. A request whose bytes span several
steps is assembled across them in the root, and the read of a request's last byte serves it and
writes its response into the root's output buffer. The end of input closes the server, and so
does the response to a request to quit, after which the next iteration exits.

The root's configuration is frozen after `init`, and a monotone counter counts the requests served,
which a request for statistics reports. Each loop iteration keeps the protocol's monitor moving
from the root's phase before the iteration to its phase after it, so the monitor's state is a
function of the root, `phaseOf`, and costs nothing at run time. One iteration uses at most two
events of standard I/O and two of the process, the sum of its branches, and the step's budget is
four times that. The program's trace invariant is conformance to the monitor, the root's
well-formedness `Server.Wf` and the frozen configuration.

The automation proves the contracts of `kvStep` and `kvInit`. It steps the monitor over each
path's events with `monitor_step` and gives `grind` the phase functions, which each definition
lists. The step's loop states in its `invariant` clause that the root stays well formed, its
configuration as it was and the monitor's run over the events so far, so each iteration's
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

open Millipede Millipede.Lib Millipede.Examples.Lru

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
  deriving Data

/-- The counts in `Io` fit the widths of the protocol and buffers. -/
public abbrev Io.Bounds (io : Io) : Prop :=
  io.hdr ≤ 2 ∧ io.lenHi < 256 ∧ io.left < 65536 ∧ io.flen < 65536 ∧
    io.got ≤ 64 ∧ io.txPos ≤ io.txLen ∧ io.txLen ≤ 64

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

/-- The buffer lengths in the engine's request and reply fit their buffers. -/
public abbrev Engine.Bounds (e : Engine) : Prop :=
  e.rep.vlen ≤ valMax ∧ e.req.klen ≤ keyMax ∧ e.req.vlen ≤ valMax

/-- The root of the server. This is data. -/
public structure Server where
  /-- the configuration, frozen after `init` -/
  cfg : Config
  /-- the count of requests served -/
  served : UInt64
  /-- whether the server has exited -/
  closed : Bool
  /-- whether the client asked the server to quit -/
  quit : Bool
  /-- the connection and the store -/
  eng : Engine
  deriving Data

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
  io.Bounds ∧ (io.hdr = 2 → 1 ≤ io.left) ∧
  (io.txPos < io.txLen → io.hdr = 0 ∧ io.Framed)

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
  r.eng.store.cache.Inv ∧ r.cfg.maxKey.toNat ≤ 16 ∧
  r.cfg.maxVal.toNat ≤ 32 ∧ r.eng.io.Wf ∧
    (r.quit = true → r.eng.io.hdr = 0) ∧ r.eng.Bounds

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
  ⟨⟨r.eng.store.view, r.served.toNat⟩, r.eng.io.input, r.eng.io.owed, r.closed⟩

/-- Nothing is owed once the response is written. -/
public theorem Io.owed_nil (io : Io) (h : io.txLen ≤ io.txPos) : io.owed = [] := by
  rw [Io.owed, List.drop_eq_nil_of_le
    (by simp only [List.length_take, Vector.length_toList]; omega),
    List.map_nil]

/-- The bytes owed while a response is pending are its next byte and those owed once it is
written. -/
public theorem Io.owed_next {io io' : Io} (h : io.txPos < io.txLen) (hl : io.txLen ≤ 64)
    (pos : io'.txPos = io.txPos + 1) (tx : io'.tx = io.tx) (len : io'.txLen = io.txLen) :
    io.owed = (io.tx[io.txPos]'(by omega)).toNat :: io'.owed := by
  simp only [Io.owed, pos, tx, len]
  rw [← List.map_cons, List.drop_eq_getElem_cons
    (by simp only [List.length_take, Vector.length_toList]; omega)]
  simp only [List.getElem_take, Vector.getElem_toList]

/-- Writing byte `j` of an array and keeping one more byte keeps that byte after the others. -/
public theorem bytesOf_set {m j : Nat} (a : Arr UInt8 m) (h : j < m) (c : UInt8) :
    bytesOf (a.set j c h) (j + 1) = bytesOf a j ++ [c.toNat] := by
  rw [bytesOf_succ _ h]
  simp only [bytesOf, Vector.getElem_set_self, List.append_cancel_right_eq, Vector.toList_set,
    List.take_set]
  rw [List.set_eq_of_length_le (by simp only [List.length_take, Vector.length_toList]; omega)]

-- read the byte `c` of a request, and say whether it is the request's last: the first byte of the
-- length, the second, which starts the body or ends an empty request, or a byte of the body, which
-- is kept while `rx` has room
set_option mp.autoProve false in
mp def feed (io : &mut Io) (c : UInt8) requires io.Bounds ∧ (io.hdr = 2 → 1 ≤ io.left)
    ensures io'.Bounds ∧ io'.txLen = io.txLen ∧ io'.txPos = io.txPos ∧ io'.tx = io.tx ∧
      (io.hdr = 1 → io'.flen = io.lenHi * 256 + c ∧ io'.got = 0) ∧
      (io.hdr = 2 → io'.flen = io.flen ∧ (io.got < 64 → io'.got = io.got + 1 ∧
        bytesOf io'.rx io'.got = bytesOf io.rx io.got ++ [c]) ∧
        (64 ≤ io.got → io'.got = io.got ∧ io'.rx = io.rx)) ∧
      (io'.hdr = 2 → 1 ≤ io'.left) ∧ (result = true → io'.hdr = 0) ∧
      (io.hdr = 0 → result = false ∧ io'.hdr = 1 ∧ io'.lenHi = c) ∧
      (io.hdr = 1 → (io.lenHi * 256 + c = 0 → result = true) ∧
        (io.lenHi * 256 + c ≠ 0 →
          result = false ∧ io'.hdr = 2 ∧ io'.left = io.lenHi * 256 + c)) ∧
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
  -- a byte past the room of `rx` is read and dropped
  if io.got < bufLen then
    io.rx[io.got] := c
    io.got := io.got + 1
  io.left := io.left - 1
  if io.left == 0 then
    io.hdr := 0
    return true
  return false

private theorem feed_post_hdr0 {io io' : Io} {c : UInt8}
    (hb : io.Bounds) (h0 : io.hdr = 0)
    (htl : io'.txLen = io.txLen) (htp : io'.txPos = io.txPos) (ht : io'.tx = io.tx)
    (hl' : io'.left = io.left) (hf' : io'.flen = io.flen) (hg' : io'.got = io.got)
    (hh : io'.hdr = 1) (hlh : io'.lenHi = c.toNat) :
    feed.Post io c false io' := by
  have := c.toNat_lt
  obtain ⟨_, _, _, _, _, _, _⟩ := hb
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    htl, htp, ht, fun h => absurd (h0 ▸ h) (by decide),
    fun h => absurd (h0 ▸ h) (by decide), fun h => absurd (hh ▸ h) (by decide),
    fun h => absurd h (by decide), fun _ => ⟨rfl, hh, hlh⟩,
    fun h => absurd (h0 ▸ h) (by decide), fun h => absurd (h0 ▸ h) (by decide)⟩

private theorem feed_post_hdr1_zero {io io' : Io} {c : UInt8}
    (hb : io.Bounds) (h1 : io.hdr = 1) (hz : io.lenHi * 256 + c.toNat = 0)
    (htl : io'.txLen = io.txLen) (htp : io'.txPos = io.txPos) (ht : io'.tx = io.tx)
    (hlh' : io'.lenHi = io.lenHi) (hl' : io'.left = io.left)
    (hf : io'.flen = io.lenHi * 256 + c.toNat) (hg : io'.got = 0) (hh : io'.hdr = 0) :
    feed.Post io c true io' := by
  have := c.toNat_lt
  obtain ⟨_, _, _, _, _, _, _⟩ := hb
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    htl, htp, ht, fun _ => ⟨hf, hg⟩, fun h => absurd (h1 ▸ h) (by decide),
    fun h => absurd (hh ▸ h) (by decide), fun _ => hh,
    fun h => absurd (h1 ▸ h) (by decide),
    fun _ => ⟨fun _ => rfl, fun h => absurd hz h⟩,
    fun h => absurd (h1 ▸ h) (by decide)⟩

private theorem feed_post_hdr1_pos {io io' : Io} {c : UInt8}
    (hb : io.Bounds) (h1 : io.hdr = 1) (hnz : io.lenHi * 256 + c.toNat ≠ 0)
    (htl : io'.txLen = io.txLen) (htp : io'.txPos = io.txPos) (ht : io'.tx = io.tx)
    (hlh' : io'.lenHi = io.lenHi)
    (hf : io'.flen = io.lenHi * 256 + c.toNat) (hg : io'.got = 0)
    (hh : io'.hdr = 2) (hl : io'.left = io.lenHi * 256 + c.toNat) :
    feed.Post io c false io' := by
  have := c.toNat_lt
  obtain ⟨_, _, _, _, _, _, _⟩ := hb
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    htl, htp, ht, fun _ => ⟨hf, hg⟩, fun h => absurd (h1 ▸ h) (by decide),
    fun _ => by omega, fun h => absurd h Bool.false_ne_true,
    fun h => absurd (h1 ▸ h) (by decide),
    fun _ => ⟨fun h => absurd h hnz, fun _ => ⟨rfl, hh, hl⟩⟩,
    fun h => absurd (h1 ▸ h) (by decide)⟩

private theorem feed_post_hdr2 {io io' : Io} {c : UInt8} {last : Bool}
    (hb : io.Bounds) (h0 : io.hdr ≠ 0) (h1 : io.hdr ≠ 1) (hpre : 1 ≤ io.left)
    (htl : io'.txLen = io.txLen) (htp : io'.txPos = io.txPos) (ht : io'.tx = io.tx)
    (hlh' : io'.lenHi = io.lenHi) (hf : io'.flen = io.flen)
    (hhb : io'.hdr = 0 ∨ io'.hdr = 2) (hlb : io'.left = io.left - 1) (hgok : io'.got ≤ 64)
    (hg : (io.got < 64 → io'.got = io.got + 1 ∧
      bytesOf io'.rx io'.got = bytesOf io.rx io.got ++ [c.toNat]) ∧
      (64 ≤ io.got → io'.got = io.got ∧ io'.rx = io.rx))
    (hl : (io'.hdr = 2 → 1 ≤ io'.left) ∧ (last = true → io'.hdr = 0))
    (hd : (io.left ≤ 1 → last = true) ∧
      (1 < io.left → last = false ∧ io'.hdr = 2 ∧ io'.left = io.left - 1)) :
    feed.Post io c last io' := by
  obtain ⟨_, _, _, _, _, _, _⟩ := hb
  have hb' : io'.Bounds := ⟨by omega, by omega, by omega, by omega, hgok, by omega, by omega⟩
  exact ⟨hb', htl, htp, ht, fun h => absurd h h1, fun _ => ⟨hf, hg⟩, hl.1, hl.2,
    fun h => absurd h h0, fun h => absurd h h1, fun _ => hd⟩

private theorem feed_post_hdr2_keep {io io' : Io} {c : UInt8} {last : Bool}
    (hb : io.Bounds) (h0 : io.hdr ≠ 0) (h1 : io.hdr ≠ 1)
    (hpre : 1 ≤ io.left) (hgot : io.got < 64)
    (htl : io'.txLen = io.txLen) (htp : io'.txPos = io.txPos) (ht : io'.tx = io.tx)
    (hlh' : io'.lenHi = io.lenHi) (hf : io'.flen = io.flen) (hg' : io'.got = io.got + 1)
    (hhb : io'.hdr = 0 ∨ io'.hdr = 2) (hlb : io'.left = io.left - 1)
    (hrx : bytesOf io'.rx io'.got = bytesOf io.rx io.got ++ [c.toNat])
    (hl : (io'.hdr = 2 → 1 ≤ io'.left) ∧ (last = true → io'.hdr = 0))
    (hd : (io.left ≤ 1 → last = true) ∧
      (1 < io.left → last = false ∧ io'.hdr = 2 ∧ io'.left = io.left - 1)) :
    feed.Post io c last io' :=
  feed_post_hdr2 hb h0 h1 hpre htl htp ht hlh' hf hhb hlb (by omega)
    ⟨fun _ => ⟨hg', hrx⟩, fun h => absurd h (by omega)⟩ hl hd

private theorem feed_post_hdr2_drop {io io' : Io} {c : UInt8} {last : Bool}
    (hb : io.Bounds) (h0 : io.hdr ≠ 0) (h1 : io.hdr ≠ 1)
    (hpre : 1 ≤ io.left) (hgot : ¬io.got < 64)
    (htl : io'.txLen = io.txLen) (htp : io'.txPos = io.txPos) (ht : io'.tx = io.tx)
    (hlh' : io'.lenHi = io.lenHi) (hf : io'.flen = io.flen) (hg' : io'.got = io.got)
    (hhb : io'.hdr = 0 ∨ io'.hdr = 2) (hlb : io'.left = io.left - 1) (hrx : io'.rx = io.rx)
    (hl : (io'.hdr = 2 → 1 ≤ io'.left) ∧ (last = true → io'.hdr = 0))
    (hd : (io.left ≤ 1 → last = true) ∧
      (1 < io.left → last = false ∧ io'.hdr = 2 ∧ io'.left = io.left - 1)) :
    feed.Post io c last io' :=
  feed_post_hdr2 hb h0 h1 hpre htl htp ht hlh' hf hhb hlb (by have := hb.2.2.2.2.1; omega)
    ⟨fun h => absurd h hgot, fun _ => ⟨hg', hrx⟩⟩ hl hd

mp prove feed by
  vcgen [feed, feed.Pre, feed.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm]
  mp_name_vcs
  all_goals mp_unfold_consts
  all_goals
    simp only [feed.Pre, Scalar.toNat_usize, Scalar.bound, sizeMax, beq_iff_eq,
      decide_eq_true_eq] at *
  mp_case obligation =>
    first
    | exact ‹_ < 64›
    | (exfalso
       have hb := (‹_ ∧ (_ = 2 → 1 ≤ _)›).1
       obtain ⟨_, _, _, _, _, _, _⟩ := hb
       have := ‹UInt8›.toNat_lt
       omega)
  · exact feed_post_hdr0 h_pre.1 ‹_› rfl rfl rfl rfl rfl rfl rfl rfl
  · exact feed_post_hdr1_zero h_pre.1 ‹_› ‹_› rfl rfl rfl rfl rfl rfl rfl rfl
  · exact feed_post_hdr1_pos h_pre.1 ‹_› ‹_› rfl rfl rfl rfl rfl rfl rfl rfl
  · have hb := h_pre.1
    have hleft := h_pre.2 (by have := hb.1; omega)
    refine feed_post_hdr2_keep (last := true)
      hb ‹_› ‹_› hleft ‹_› rfl rfl rfl rfl rfl rfl
      (.inl rfl) rfl (by simp only [bytesOf_set])
      ⟨fun h => by contradiction, fun _ => rfl⟩
      ⟨fun _ => rfl, fun h => by (try dsimp only at *); omega⟩
  · have hb := h_pre.1
    have hleft := h_pre.2 (by have := hb.1; omega)
    have h2 : ‹Io›.hdr = 2 := by have := hb.1; omega
    refine feed_post_hdr2_keep (last := false)
      hb ‹_› ‹_› hleft ‹_› rfl rfl rfl rfl rfl rfl
      (.inr h2) rfl (by simp only [bytesOf_set])
      ⟨fun _ => by dsimp only; omega, fun h => absurd h Bool.false_ne_true⟩
      ⟨fun h => by (try dsimp only at *); omega,
        fun _ => ⟨rfl, by dsimp only; exact h2, rfl⟩⟩
  · have hb := h_pre.1
    have hleft := h_pre.2 (by have := hb.1; omega)
    refine feed_post_hdr2_drop (last := true)
      hb ‹_› ‹_› hleft ‹_› rfl rfl rfl rfl rfl rfl
      (.inl rfl) rfl rfl
      ⟨fun h => by contradiction, fun _ => rfl⟩
      ⟨fun _ => rfl, fun h => by (try dsimp only at *); omega⟩
  · have hb := h_pre.1
    have hleft := h_pre.2 (by have := hb.1; omega)
    have h2 : ‹Io›.hdr = 2 := by have := hb.1; omega
    refine feed_post_hdr2_drop (last := false)
      hb ‹_› ‹_› hleft ‹_› rfl rfl rfl rfl rfl rfl
      (.inr h2) rfl rfl
      ⟨fun _ => by dsimp only; omega, fun h => absurd h Bool.false_ne_true⟩
      ⟨fun h => by (try dsimp only at *); omega,
        fun _ => ⟨rfl, by dsimp only; exact h2, rfl⟩⟩

/-- A byte that `feed` reads moves the place in the stream as the model's `Input.feed` does: to
the place after it, or to the end of the frame it completes, whose length and first bytes the
connection then holds. -/
theorem feed_input {io io' : Io} {c : UInt8} {last : Bool}
    (hbnd : io.Bounds) (h : feed.Post io c last io') :
    Spec.Input.feed c.toNat io.input =
      if last then .frame io'.flen (bytesOf io'.rx io'.got) else .more io'.input := by
  obtain ⟨-, -, -, -, f1, f2, -, -, h0, h1, h2⟩ := h
  have hdr := hbnd.1
  have hgot := hbnd.2.2.2.2.1
  by_cases c0 : io.hdr = 0
  · obtain ⟨rfl, d1, d2⟩ := h0 c0
    simp only [Io.input, Spec.Input.feed, c0, ↓reduceIte, d1, d2, Bool.false_eq_true,
      Nat.one_ne_zero]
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
    have hlen : (bytesOf io.rx io.got).length = io.got := by
      simp only [bytesOf, List.length_map, List.length_take, Vector.length_toList]; omega
    by_cases z : io.left ≤ 1
    · obtain rfl := (h2 c2).1 z
      by_cases g : io.got < 64
      · simp only [Io.input, Spec.Input.feed, c0, c1, ↓reduceIte, Spec.frameMax, fl,
          (fsome g).2, hlen, g, z]
      · obtain ⟨fg, fr⟩ := fnone (by omega)
        simp only [Io.input, Spec.Input.feed, c0, c1, ↓reduceIte, Spec.frameMax, fl, fg, fr,
          hlen, g, z]
    · obtain ⟨rfl, d1, d2⟩ := (h2 c2).2 (by omega)
      by_cases g : io.got < 64
      · simp only [Io.input, Spec.Input.feed, c0, c1, ↓reduceIte, Spec.frameMax, fl,
          (fsome g).2, hlen, g, z, d1, d2, Bool.false_eq_true, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide]
      · obtain ⟨fg, fr⟩ := fnone (by omega)
        simp only [Io.input, Spec.Input.feed, c0, c1, ↓reduceIte, Spec.frameMax, fl, fg, fr,
          hlen, g, z, d1, d2, Bool.false_eq_true, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide]

/-- A byte read as a word is the same byte. -/
theorem byte_of {a : UInt64} (h : a.toNat < 256) : a.toUInt8.toNat = a.toNat := by
  simp only [UInt64.toNat_toUInt8]; exact Nat.mod_eq_of_lt h

/-- A status is 0 exactly when its number is. -/
theorem toNat_eq_zero {a : UInt8} : a.toNat = 0 ↔ a = 0 := by
  rw [← UInt8.toNat_inj]; rfl

private theorem decode_of_parse_post {rx : Vector UInt8 64} {n : Nat} {x : Slice UInt8}
    {q q' : Request} {st : UInt8}
    (hx : if 0 = 0 ∧ n - 0 = 64 then x.toList = rx.toList
      else x.toList = List.take (n - 0) (List.drop 0 rx.toList))
    (hp : parse.Post x q st q') :
    Spec.decode (bytesOf rx n) =
      if st = 0 then .ok q'.spec else .error ⟨st.toNat, q'.id.toNat, []⟩ := by
  have hx' : x.toList = rx.toList.take n := by
    by_cases h64 : n = 64 <;> simp_all [List.take_of_length_le]
  simp only [parse.Post, hx'] at hp
  simpa only [bytesOf, List.map_take, toNat_eq_zero] using hp.2.2.2

-- serve the request whose body `e.io` has read, with the statistic `served`, and write its
-- response; say whether the request asks the server to quit
set_option mp.autoProve false in
mp def serve (e : &mut Engine) (cfg : &Config) (served : UInt64)
    requires e.store.cache.Inv ∧ cfg.maxKey.toNat ≤ 16 ∧
      cfg.maxVal.toNat ≤ 32 ∧ e.io.Bounds ∧
      e.Bounds
    ensures e'.io.Bounds ∧ e'.store.cache.Inv ∧ e'.Bounds ∧
      e'.io.txPos = 0 ∧ e'.io.Framed ∧
      e'.io.hdr = e.io.hdr ∧ e'.io.lenHi = e.io.lenHi ∧
      (cfg.maxKey.toNat = 16 → cfg.maxVal.toNat = 32 →
        ((⟨e.store.view, served⟩ : Spec.Model).answerFrame e.io.flen
          (bytesOf e.io.rx e.io.got)).after = ⟨e'.store.view, served⟩ ∧
        e'.io.owed = ((⟨e.store.view, served⟩ : Spec.Model).answerFrame e.io.flen
          (bytesOf e.io.rx e.io.got)).response.encode) ∧
      (result = true → Spec.isQuitFrame ⟨e.io.flen, bytesOf e.io.rx e.io.got⟩ = true) :
    Bool := do
  e.io.txPos := 0
  if e.io.flen > bufLen then
    let n := respond (&mut e.io.tx) statusTooLarge 0 (&e.rep.val) 0
    e.io.txLen := n
    return false
  let st := parse (&e.io.rx[0...<e.io.got]) (&mut e.req)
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

private theorem io_owed_respond {io' : Io} {status id : Nat} {val : List Nat}
    (hp : io'.txPos = 0)
    (hw : written (io'.tx.toList.map UInt8.toNat) io'.txLen = encodeResp status id val) :
    io'.owed = Spec.Response.encode ⟨status, id, val⟩ := by
  simp only [Io.owed, hp, Spec.Response.encode, List.drop_zero]
  simpa only [written, List.map_take] using hw

private theorem serve_post_err_of {e e' : Engine} {cfg : Config} {served : UInt64}
    {status id vlen : Nat} {val : List Nat}
    (hbnd : e.io.Bounds) (hinv : e'.store.cache.Inv) (heb : e'.Bounds)
    (hp0 : e'.io.txPos = 0)
    (hhdr : e'.io.hdr = e.io.hdr) (hlh : e'.io.lenHi = e.io.lenHi)
    (hlft : e'.io.left = e.io.left) (hfl : e'.io.flen = e.io.flen) (hgt : e'.io.got = e.io.got)
    (hl : e'.io.txLen = 9 + vlen) (hvlen : vlen ≤ 32)
    (hfr : (e'.io.tx[0]'idx0).toNat * 256 + (e'.io.tx[1]'idx1).toNat + 2 = e'.io.txLen)
    (hwr : written (e'.io.tx.toList.map UInt8.toNat) e'.io.txLen = encodeResp status id val)
    (hans : cfg.maxKey.toNat = 16 → cfg.maxVal.toNat = 32 →
      ((⟨e.store.view, served.toNat⟩ : Spec.Model).answerFrame e.io.flen
        (bytesOf e.io.rx e.io.got)).after = ⟨e'.store.view, served.toNat⟩ ∧
      ((⟨e.store.view, served.toNat⟩ : Spec.Model).answerFrame e.io.flen
        (bytesOf e.io.rx e.io.got)).response = ⟨status, id, val⟩) :
    serve.Post e cfg served false e' := by
  obtain ⟨_, _, _, _, _, _, _⟩ := hbnd
  have hb' : e'.io.Bounds :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨hb', hinv, heb, hp0, ⟨by omega, hfr⟩, hhdr, hlh, ?_,
    fun h => Bool.false_ne_true h |>.elim⟩
  intro hk hv
  obtain ⟨ha, hr⟩ := hans hk hv
  exact ⟨ha, hr ▸ io_owed_respond hp0 hwr⟩

private theorem serve_post_tooLarge {e e' : Engine} {cfg : Config} {served : UInt64}
    (hbnd : e.io.Bounds) (hinv : e'.store.cache.Inv) (heb : e'.Bounds)
    (hp0 : e'.io.txPos = 0)
    (hhdr : e'.io.hdr = e.io.hdr) (hlh : e'.io.lenHi = e.io.lenHi)
    (hlft : e'.io.left = e.io.left) (hfl : e'.io.flen = e.io.flen) (hgt_e : e'.io.got = e.io.got)
    (hs : e'.store = e.store) (hl : e'.io.txLen = 9)
    (hfr : (e'.io.tx[0]'idx0).toNat * 256 + (e'.io.tx[1]'idx1).toNat + 2 = e'.io.txLen)
    (hwr : written (e'.io.tx.toList.map UInt8.toNat) e'.io.txLen = encodeResp 3 0 [])
    (hgt : 64 < e.io.flen) :
    serve.Post e cfg served false e' :=
  serve_post_err_of hbnd hinv heb hp0 hhdr hlh hlft hfl hgt_e (vlen := 0) hl (by omega) hfr hwr
    fun _ _ => by
      simp only [Spec.Model.answerFrame, Spec.frameMax, hgt, ↓reduceIte,
        Spec.Status.tooLarge, hs, and_self]

private theorem serve_post_badParse {e e' : Engine} {cfg : Config} {served : UInt64}
    {st : UInt8} {id : UInt64} {q : Spec.Request}
    (hbnd : e.io.Bounds) (hinv : e'.store.cache.Inv) (heb : e'.Bounds)
    (hp0 : e'.io.txPos = 0)
    (hhdr : e'.io.hdr = e.io.hdr) (hlh : e'.io.lenHi = e.io.lenHi)
    (hlft : e'.io.left = e.io.left) (hfl : e'.io.flen = e.io.flen) (hgt_e : e'.io.got = e.io.got)
    (hs : e'.store = e.store) (hl : e'.io.txLen = 9)
    (hfr : (e'.io.tx[0]'idx0).toNat * 256 + (e'.io.tx[1]'idx1).toNat + 2 = e'.io.txLen)
    (hwr : written (e'.io.tx.toList.map UInt8.toNat) e'.io.txLen = encodeResp st.toNat id.toNat [])
    (hle : ¬64 < e.io.flen) (hne : st ≠ 0)
    (hdec : Spec.decode (bytesOf e.io.rx e.io.got) =
      if st = 0 then .ok q else .error ⟨st.toNat, id.toNat, []⟩) :
    serve.Post e cfg served false e' :=
  serve_post_err_of hbnd hinv heb hp0 hhdr hlh hlft hfl hgt_e (vlen := 0) hl (by omega) hfr hwr
    fun _ _ => by
      simp only [Spec.Model.answerFrame, Spec.frameMax, hle, ↓reduceIte, hdec, hne, hs,
        and_self]

private theorem serve_post_handleErr {e e' : Engine} {cfg : Config} {served : UInt64}
    {res : Result UInt8 PUnit} {s : UInt8}
    (herr : res = err s)
    (herr_st : ∀ x : UInt8, res = err x → e'.store = e.store ∧ e'.rep = e.rep)
    (hbnd : e.io.Bounds) (hinv0 : e.store.cache.Inv) (heb : e'.Bounds)
    (hp0 : e'.io.txPos = 0)
    (hhdr : e'.io.hdr = e.io.hdr) (hlh : e'.io.lenHi = e.io.lenHi)
    (hlft : e'.io.left = e.io.left) (hfl : e'.io.flen = e.io.flen) (hgt_e : e'.io.got = e.io.got)
    (hl : e'.io.txLen = 9)
    (hfr : (e'.io.tx[0]'idx0).toNat * 256 + (e'.io.tx[1]'idx1).toNat + 2 = e'.io.txLen)
    (hwr : written (e'.io.tx.toList.map UInt8.toNat) e'.io.txLen =
      encodeResp s.toNat e'.req.id.toNat [])
    (hle : ¬64 < e.io.flen) (hdec : Spec.decode (bytesOf e.io.rx e.io.got) = .ok e'.req.spec)
    (hans : cfg.maxKey.toNat = 16 → cfg.maxVal.toNat = 32 →
      (⟨e.store.view, served.toNat⟩ : Spec.Model).answer e'.req.spec =
        ⟨⟨e'.store.view, served.toNat⟩, Reply.response res e'.rep e'.req.id.toNat⟩) :
    serve.Post e cfg served false e' := by
  have ⟨hs', _⟩ := herr_st s herr
  have hinv : e'.store.cache.Inv := hs' ▸ hinv0
  refine serve_post_err_of hbnd hinv heb hp0 hhdr hlh hlft hfl hgt_e
    (vlen := 0) hl (by omega) hfr hwr
    fun hk hv => ?_
  have h := hans hk hv
  rw [herr, hs'] at h
  rw [hs']
  simp only [Spec.Model.answerFrame, Spec.frameMax, hle, ↓reduceIte, hdec]
  exact ⟨congrArg Spec.Served.after h, congrArg Spec.Served.response h⟩

private theorem serve_post_ok {e e' : Engine} {cfg : Config} {served : UInt64} {res : Bool}
    (hbnd : e.io.Bounds) (hinv : e'.store.cache.Inv) (heb : e'.Bounds) (hp0 : e'.io.txPos = 0)
    (hhdr : e'.io.hdr = e.io.hdr) (hlh : e'.io.lenHi = e.io.lenHi)
    (hlft : e'.io.left = e.io.left) (hfl : e'.io.flen = e.io.flen) (hgt_e : e'.io.got = e.io.got)
    (hl : e'.io.txLen = 9 + e'.rep.vlen)
    (hfr : (e'.io.tx[0]'idx0).toNat * 256 + (e'.io.tx[1]'idx1).toNat + 2 = e'.io.txLen)
    (hwr : written (e'.io.tx.toList.map UInt8.toNat) e'.io.txLen =
      encodeResp e'.rep.status.toNat e'.req.id.toNat (bytesOf e'.rep.val e'.rep.vlen))
    (hle : ¬64 < e.io.flen) (hdec : Spec.decode (bytesOf e.io.rx e.io.got) = .ok e'.req.spec)
    (hans : cfg.maxKey.toNat = 16 → cfg.maxVal.toNat = 32 →
      (⟨e.store.view, served.toNat⟩ : Spec.Model).answer e'.req.spec =
        ⟨⟨e'.store.view, served.toNat⟩,
          ⟨e'.rep.status.toNat, e'.req.id.toNat, bytesOf e'.rep.val e'.rep.vlen⟩⟩)
    (hres : res = (e'.req.op == opQuit)) :
    serve.Post e cfg served res e' := by
  obtain ⟨_, _, _, _, _, _, _⟩ := hbnd
  have := heb.1
  unfold valMax at this
  have hb' : e'.io.Bounds :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨hb', hinv, heb, hp0, ⟨by omega, hfr⟩, hhdr, hlh, ?_, ?_⟩
  · intro hk hv
    simp only [Spec.Model.answerFrame, Spec.frameMax, hle, ↓reduceIte, hdec]
    exact ⟨congrArg Spec.Served.after (hans hk hv),
      (congrArg Spec.Served.response (hans hk hv)) ▸ io_owed_respond hp0 hwr⟩
  · intro hr
    have hop : e'.req.op.toNat = 5 := by
      have : (e'.req.op == opQuit) = true := hres ▸ hr
      have : e'.req.op = 5 := by simpa only [opQuit, beq_iff_eq] using this
      simp only [this, UInt8.reduceToNat]
    simp only [Spec.isQuitFrame, Spec.frameMax, show e.io.flen ≤ 64 by omega, hdec,
      Request.spec, hop, decide_true, beq_self_eq_true, Bool.and_self]

private theorem respond_pre_of_parse {tx : Arr UInt8 64} {st : UInt8} {val : Arr UInt8 valMax}
    {x : Slice UInt8} {q q' : Request} {pst : UInt8}
    (hp : parse.Post x q pst q') : respond.Pre tx st q'.id val 0 :=
  ⟨hp.2.2.1, by decide, by decide⟩

private theorem respond_pre_of_handle {tx : Arr UInt8 64} {x : Slice UInt8} {q q' : Request}
    {pst : UInt8} (hp : parse.Post x q pst q') {s s' : Store} {cfg : Config} {served : UInt64}
    {rep rep' : Reply} {res : Result UInt8 PUnit}
    (hh : handle.Post s q' cfg served rep res s' rep') :
    respond.Pre tx rep'.status q'.id rep'.val rep'.vlen :=
  ⟨hp.2.2.1, hh.1.2.1, by have := hh.1.2.1; unfold valMax at *; omega⟩

private theorem respond_post_nat {tx' : Arr UInt8 64} {n : Nat} {status : UInt8} {id : Nat}
    {val : List UInt8} (h : written tx'.toList n = encodeRespBytes status id val) :
    written (tx'.toList.map UInt8.toNat) n =
      encodeResp status.toNat id (val.map UInt8.toNat) := by
  rw [← encodeResp_bytes]
  simpa only [written, List.map_take] using congrArg (List.map UInt8.toNat) h

mp prove serve by
  vcgen [serve, serve.Pre, serve.Post, Millipede.Branch.arm_spec, -Millipede.Branch.arm]
  mp_name_vcs
  all_goals mp_unfold_consts
  mp_case obligation =>
    try mp_split_hyps
    try simp only [serve.Pre, Io.Bounds] at *
    try mp_split_hyps
    first | omega | (exfalso; omega)
  case pre.Millipede.Examples.Kv.respond.then =>
    exact ⟨by decide, by decide⟩
  case pre.Millipede.Examples.Kv.parse.else =>
    exact h_pre.2.2.2.2.2
  case pre.Millipede.Examples.Kv.respond.else.then |
      pre.Millipede.Examples.Kv.respond.else.else.handle_err =>
    exact respond_pre_of_parse h_parse
  case pre.Millipede.Examples.Kv.handle.else.else =>
    exact ⟨h_pre.1, h_parse.1, h_parse.2.1, h_pre.2.2.2.2.1, h_pre.2.1, h_pre.2.2.1⟩
  case pre.Millipede.Examples.Kv.respond.else.else.handle_ok =>
    exact respond_pre_of_handle h_parse h_handle
  case post.then =>
    have hwr := respond_post_nat h_respond.2.1
    simp only [serve.Pre, respond.Post, decide_eq_true_eq, List.take_zero, List.map_nil,
      UInt8.reduceToNat, UInt64.reduceToNat] at h_pre h_then h_respond hwr
    exact serve_post_tooLarge h_pre.2.2.2.1 h_pre.1 h_pre.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl
      h_respond.1 h_respond.2.2 hwr h_then
  case post.else =>
    have := h_pre.2.2.2.1.2.2.2.2.1
    unfold sizeMax
    omega
  case post.else.then =>
    have hwr := respond_post_nat h_respond.2.1
    simp only [serve.Pre, respond.Post, decide_eq_true_eq, bne_iff_ne, ne_eq,
      List.take_zero, List.map_nil, UInt8.ofNat_toNat] at h_pre h_else h_then h_respond hwr
    have hparse := decode_of_parse_post ‹_› h_parse
    exact serve_post_badParse h_pre.2.2.2.1 h_pre.1 ⟨h_pre.2.2.2.2.1, h_parse.1, h_parse.2.1⟩
      rfl rfl rfl rfl rfl rfl rfl
      h_respond.1 h_respond.2.2 hwr h_else h_then hparse
  case post.else.else.handle_err =>
    have hwr := respond_post_nat h_respond.2.1
    simp only [serve.Pre, handle.Post, respond.Post, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Decidable.not_not, List.take_zero, List.map_nil,
      UInt8.ofNat_toNat] at h_pre h_else h_else_2 h_handle h_respond hwr
    have hparse := decode_of_parse_post ‹_› h_parse
    simp only [h_else_2, ↓reduceIte] at hparse
    exact serve_post_handleErr h_handle_err h_handle.2 h_pre.2.2.2.1 h_pre.1
      ⟨h_handle.1.2.1, h_parse.1, h_parse.2.1⟩ rfl rfl rfl rfl rfl rfl
      h_respond.1 h_respond.2.2 hwr h_else hparse h_handle.1.2.2
  case post.else.else.handle_ok =>
    have hwr := respond_post_nat h_respond.2.1
    simp only [serve.Pre, handle.Post, respond.Post, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Decidable.not_not, UInt8.ofNat_toNat] at h_pre h_else h_else_2 h_handle h_respond hwr
    have hparse := decode_of_parse_post ‹_› h_parse
    simp only [h_else_2, ↓reduceIte] at hparse
    refine serve_post_ok h_pre.2.2.2.1 (h_handle.1.1 _ h_handle_ok)
      ⟨h_handle.1.2.1, h_parse.1, h_parse.2.1⟩ rfl rfl rfl rfl rfl rfl
      h_respond.1 h_respond.2.2 (by simpa only [bytesOf] using hwr) h_else hparse
      ?_ (by simp only [opQuit])
    intro hk hv
    have h := h_handle.1.2.2 hk hv
    rwa [h_handle_ok] at h

/-- The end-of-stream invariants tracked across one or more actions of `kv`: a quit flag stays
set, closing requires having been closed, quitting, or reading end-of-input, quitting requires
having been quitting or completing a quit request frame, and an exit occurs only once closed,
quitting, or after end-of-input. -/
@[expose] public def Server.StepEnds (r r' : Server) (events : List Event) : Prop :=
  (r.quit = true → r'.quit = true) ∧
  (r'.closed = true → r.closed = true ∨ r'.quit = true ∨
    ⟨.toServer, .eof⟩ ∈ Trace.Monitor.view kvPort .server events) ∧
  (r'.quit = true →
    r.quit = true ∨ Spec.hasQuitFrom r.eng.io.input (Spec.reads events) = true) ∧
  (⟨.toClient, .close⟩ ∈ Trace.Monitor.view kvPort .server events →
    r.closed = true ∨ r'.quit = true ∨
    ⟨.toServer, .eof⟩ ∈ Trace.Monitor.view kvPort .server events) ∧
  r'.eng.io.input = ((Spec.reads events).foldl Spec.Split.feed ⟨[], r.eng.io.input⟩).input

private theorem stepEnds_rfl (r : Server) : r.StepEnds r [] :=
  ⟨id, fun h => .inl h, fun h => .inl h,
    fun h => by simp only [Trace.Monitor.view, List.filterMap_nil, List.flatten_nil,
      List.not_mem_nil] at h, rfl⟩

private theorem stepEnds_trans {r0 r1 r2 : Server} {e1 e2 : List Event}
    (h1 : r0.StepEnds r1 e1) (h2 : r1.StepEnds r2 e2) :
    r0.StepEnds r2 (e1 ++ e2) := by
  refine ⟨fun h => h2.1 (h1.1 h), ?_, ?_, ?_, ?_⟩
  · intro hc
    rcases h2.2.1 hc with h1c | hq | heof
    · rcases h1.2.1 h1c with h0c | h1q | heof1
      · exact .inl h0c
      · exact .inr (.inl (h2.1 h1q))
      · exact .inr (.inr (by rw [Spec.view_append]; exact List.mem_append_left _ heof1))
    · exact .inr (.inl hq)
    · exact .inr (.inr (by rw [Spec.view_append]; exact List.mem_append_right _ heof))
  · intro hq
    rcases h2.2.2.1 hq with h1q | hqf
    · rcases h1.2.2.1 h1q with h0q | hqf0
      · exact .inl h0q
      · exact .inr (by rw [Spec.reads_append, Spec.hasQuitFrom_append, hqf0, Bool.true_or])
    · refine .inr ?_
      rw [Spec.reads_append, Spec.hasQuitFrom_append, ← h1.2.2.2.2, hqf, Bool.or_true]
  · intro hcl
    simp only [Spec.view_append, List.mem_append] at hcl
    rcases hcl with hcl1 | hcl2
    · rcases h1.2.2.2.1 hcl1 with h0c | h1q | heof1
      · exact .inl h0c
      · exact .inr (.inl (h2.1 h1q))
      · exact .inr (.inr (by rw [Spec.view_append]; exact List.mem_append_left _ heof1))
    · rcases h2.2.2.2.1 hcl2 with h1c | h2q | heof2
      · rcases h1.2.1 h1c with h0c | h1q | heof1
        · exact .inl h0c
        · exact .inr (.inl (h2.1 h1q))
        · exact .inr (.inr (by rw [Spec.view_append]; exact List.mem_append_left _ heof1))
      · exact .inr (.inl h2q)
      · exact .inr (.inr (by rw [Spec.view_append]; exact List.mem_append_right _ heof2))
  · rw [Spec.reads_append, List.foldl_append, Spec.split_feed_input, ← h1.2.2.2.2]
    exact h2.2.2.2.2

-- single-action transition predicate used to verify the loop body of `kvStep`

private def StepRel (r r' : Server) (events : List Event) : Prop :=
  r'.Wf ∧ r'.cfg = r.cfg ∧
    (Trace.Always readByte.Assumption events →
      protocol.run (phaseOf r) events = some (phaseOf r')) ∧
    (r.cfg = cfg0 → Trace.Always readByte.Assumption events →
      (Spec.wire 0).run (connOf r) events = some (connOf r')) ∧
    (Trace.Always readByte.Assumption events → r.StepEnds r' events)

private theorem act_post_closed {r : Server} {e : Event}
    (hwf : r.Wf) (hc : r.closed = true) (hcall : e.call.name = .syscall 60) :
    StepRel r r [e] := by
  have hr : ExternName.syscall 60 ≠ readName := by decide
  have hp : ExternName.syscall 60 ≠ putName := by decide
  refine ⟨hwf, rfl, ?_, ?_, ?_⟩
  · intro _
    monitor_step
    simp only [hcall, hr, hp, ↓reduceIte, phaseOf, hc, Phase.exits]
  · intro _ _
    monitor_step
    simp only [Spec.Conn.step, Spec.Conn.exit, hcall, hr, hp, ↓reduceIte, connOf, hc, true_or]
  · intro _
    exact ⟨id, fun _ => .inl hc, fun hq => .inl hq, fun _ => .inl hc,
      by simp only [Spec.reads, Spec.readOf, hcall, hr, false_and, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_nil]⟩

private theorem act_post_quit {r r' : Server} {e : Event}
    (hwf : r.Wf) (hc : r.closed = false) (htx : r.eng.io.txLen ≤ r.eng.io.txPos)
    (hq : r.quit = true) (hcall : e.call.name = .syscall 60)
    (hcfg' : r'.cfg = r.cfg) (hserv' : r'.served = r.served) (hc' : r'.closed = true)
    (hq' : r'.quit = r.quit) (heng' : r'.eng = r.eng) :
    StepRel r r' [e] := by
  have hr : ExternName.syscall 60 ≠ readName := by decide
  have hp : ExternName.syscall 60 ≠ putName := by decide
  have hhdr : r.eng.io.hdr = 0 := hwf.2.2.2.2.1 hq
  have hwf' : r'.Wf := ⟨heng' ▸ hwf.1, hcfg' ▸ hwf.2.1, hcfg' ▸ hwf.2.2.1,
    heng' ▸ hwf.2.2.2.1, fun h => by rw [heng']; exact hwf.2.2.2.2.1 (hq'.symm ▸ h),
    heng' ▸ hwf.2.2.2.2.2⟩
  refine ⟨hwf', hcfg', ?_, ?_, ?_⟩
  · intro _
    monitor_step
    have hnot : ¬r.eng.io.txPos < r.eng.io.txLen := by omega
    simp only [hcall, hr, hp, ↓reduceIte, phaseOf, hc, hc', Bool.false_eq_true, Io.phase, hnot,
      hhdr, Phase.exits]
  · intro _ _
    monitor_step
    have howed : r.eng.io.owed = [] := Io.owed_nil r.eng.io htx
    simp only [Spec.Conn.step, Spec.Conn.exit, hcall, hr, hp, ↓reduceIte, connOf, Io.input, hhdr,
      howed, hc, hc', hserv', heng', Spec.Input.isIdle, Bool.false_eq_true, and_self, false_or]
  · intro _
    exact ⟨fun _ => hq'.trans hq, fun _ => .inr (.inl (hq'.trans hq)),
      fun _ => .inl hq, fun _ => .inr (.inl (hq'.trans hq)),
      by simp only [Spec.reads, Spec.readOf, hcall, hr, false_and, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_nil, heng']⟩

private theorem act_post_put {r r' : Server} {e : Event} {b : UInt8}
    (hwf : r.Wf) (hc : r.closed = false) (hlt : r.eng.io.txPos < r.eng.io.txLen)
    (hb : b = r.eng.io.tx[r.eng.io.txPos]'(by have := hwf.2.2.2.1.1.2.2.2.2.2.2; omega))
    (hname : e.call.name = putName) (hargs : e.call.args = [b.toNat])
    (hcfg' : r'.cfg = r.cfg) (hserv' : r'.served = r.served) (hc' : r'.closed = false)
    (hq' : r'.quit = r.quit) (hs' : r'.eng.store = r.eng.store)
    (hrep' : r'.eng.rep = r.eng.rep) (hreq' : r'.eng.req = r.eng.req)
    (hhdr' : r'.eng.io.hdr = r.eng.io.hdr) (hlh' : r'.eng.io.lenHi = r.eng.io.lenHi)
    (hlft' : r'.eng.io.left = r.eng.io.left) (hfl' : r'.eng.io.flen = r.eng.io.flen)
    (hgt' : r'.eng.io.got = r.eng.io.got) (hrx' : r'.eng.io.rx = r.eng.io.rx)
    (htx' : r'.eng.io.tx = r.eng.io.tx) (htl' : r'.eng.io.txLen = r.eng.io.txLen)
    (htp' : r'.eng.io.txPos = r.eng.io.txPos + 1) :
    StepRel r r' [e] := by
  have hb256 : b.toNat < 256 := b.toNat_lt
  have hwio := hwf.2.2.2.1
  have ⟨hb_hdr, hb_lh, hb_lft, hb_fl, hb_gt, _, hb_tl⟩ := hwio.1
  have ⟨hhdr, hfr⟩ := hwio.2.2 hlt
  have hb' : r'.eng.io.Bounds :=
    ⟨hhdr' ▸ hb_hdr, hlh' ▸ hb_lh, hlft' ▸ hb_lft, hfl' ▸ hb_fl, hgt' ▸ hb_gt,
      by omega, htl' ▸ hb_tl⟩
  have hwf' : r'.Wf := by
    refine ⟨hs' ▸ hwf.1, hcfg' ▸ hwf.2.1, hcfg' ▸ hwf.2.2.1, ⟨hb', ?_, ?_⟩, ?_,
      ⟨hrep' ▸ hwf.2.2.2.2.2.1, hreq' ▸ hwf.2.2.2.2.2.2.1, hreq' ▸ hwf.2.2.2.2.2.2.2⟩⟩
    · intro h; rw [hlft']; exact hwio.2.1 (hhdr' ▸ h)
    · intro _; refine ⟨hhdr' ▸ hhdr, ⟨by rw [htl']; exact hfr.1,
        by rw [htl', htx']; exact hfr.2⟩⟩
    · intro h; rw [hhdr']; exact hwf.2.2.2.2.1 (hq' ▸ h)
  refine ⟨hwf', hcfg', ?_, ?_, ?_⟩
  · intro _
    monitor_step
    simp only [hname, hargs, ↓reduceIte, show putName ≠ readName by decide,
      List.length_singleton, List.headD_cons]
    simp only [phaseOf, hc, hc', Bool.false_eq_true, ↓reduceIte, Io.phase, hlt, htp', htl']
    by_cases hp0 : r.eng.io.txPos = 0
    · have hlen2 : 2 ≤ r.eng.io.txLen := hfr.1
      have h1lt : 0 + 1 < r.eng.io.txLen := by omega
      have hb0 : b.toNat = (r.eng.io.tx[0]'idx0).toNat := by subst hb; simp only [hp0]
      simp only [Phase.write, (r.eng.io.tx[0]'idx0).toNat_lt, ↓reduceIte, hp0, h1lt,
        show 0 + 1 ≠ 0 by decide, hb0, htx']
    · by_cases hp1 : r.eng.io.txPos = 1
      · have hb1 : b.toNat = (r.eng.io.tx[1]'idx1).toNat := by subst hb; simp only [hp1]
        have hb1lt : (r.eng.io.tx[1]'idx1).toNat < 256 := (r.eng.io.tx[1]'idx1).toNat_lt
        simp only [Phase.write, hp1, Nat.one_ne_zero, ↓reduceIte, hb1, hb1lt]
        by_cases hsum : (r.eng.io.tx[0]'idx0).toNat * 256 + (r.eng.io.tx[1]'idx1).toNat = 0
        · have hlen2 : r.eng.io.txLen = 2 := by have := hfr.2; omega
          simp only [hsum, ↓reduceIte, hlen2, show ¬1 + 1 < 2 by decide, hhdr', hhdr]
        · have hlt2 : 2 < r.eng.io.txLen := by
            have := hfr.2
            have := (r.eng.io.tx[0]'idx0).toNat_lt
            have := (r.eng.io.tx[1]'idx1).toNat_lt
            omega
          have hbody : (r.eng.io.tx[0]'idx0).toNat * 256 + (r.eng.io.tx[1]'idx1).toNat =
              r.eng.io.txLen - 2 := Nat.eq_sub_of_add_eq hfr.2
          simp only [↓reduceIte, show 1 + 1 < r.eng.io.txLen by omega,
            show 1 + 1 ≠ 0 by decide, show 1 + 1 ≠ 1 by decide, hbody,
            show r.eng.io.txLen - 2 = r.eng.io.txLen - (1 + 1) from rfl,
            show r.eng.io.txLen - (1 + 1) ≠ 0 by omega]
      · simp only [Phase.write, hp0, hp1, ↓reduceIte, hb256]
        by_cases hlast : r.eng.io.txLen - r.eng.io.txPos ≤ 1
        · have hposn : ¬r.eng.io.txPos + 1 < r.eng.io.txLen := by omega
          simp only [hlast, ↓reduceIte, hposn, hhdr', hhdr]
        · have hposlt : r.eng.io.txPos + 1 < r.eng.io.txLen := by omega
          have hsub :
              r.eng.io.txLen - r.eng.io.txPos - 1 = r.eng.io.txLen - (r.eng.io.txPos + 1) := by
            omega
          simp only [hlast, ↓reduceIte, hposlt, show r.eng.io.txPos + 1 ≠ 0 by omega,
            show r.eng.io.txPos + 1 ≠ 1 by omega, hsub]
  · intro _ _
    monitor_step
    simp only [Spec.Conn.step, Spec.Conn.write, hname, hargs, show putName ≠ readName by decide,
      ↓reduceIte, connOf, hc, hc']
    have howed := Io.owed_next hlt (by have := hwf.2.2.2.1.1.2.2.2.2.2.2; omega) htp' htx' htl'
    have hin' : r'.eng.io.input = r.eng.io.input := by
      simp only [Io.input, hhdr', hlh', hfl', hgt', hrx', hlft']
    subst hb
    rw [howed]
    simp only [↓reduceIte, hs', hserv', hin']
  · intro _
    have hin' : r'.eng.io.input = r.eng.io.input := by
      simp only [Io.input, hhdr', hlh', hfl', hgt', hrx', hlft']
    refine ⟨fun h => hq'.trans h, fun h => absurd (hc' ▸ h) Bool.false_ne_true,
      fun h => .inl (hq' ▸ h), fun h => absurd h (close_not_mem_view_put hname hargs),
      by simp only [Spec.reads, Spec.readOf, hname, show putName ≠ readName by decide,
        false_and, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_nil, hin']⟩

private theorem act_post_eof {r r' : Server} {e : Event} {c : UInt64}
    (hwf : r.Wf) (hc : r.closed = false) (htx : r.eng.io.txLen ≤ r.eng.io.txPos)
    (_hq : r.quit = false) (hge : 256 ≤ c.toNat)
    (hname : e.call.name = readName) (hans : c.toNat = e.answer.result % 2 ^ 64)
    (hass256 : readByte.Assumption e → c.toNat ≤ 256)
    (hcfg' : r'.cfg = r.cfg) (hserv' : r'.served = r.served) (hc' : r'.closed = true)
    (hq' : r'.quit = r.quit) (heng' : r'.eng = r.eng) :
    StepRel r r' [e] := by
  have hwf' : r'.Wf := ⟨heng' ▸ hwf.1, hcfg' ▸ hwf.2.1, hcfg' ▸ hwf.2.2.1,
    heng' ▸ hwf.2.2.2.1, fun h => by rw [heng']; exact hwf.2.2.2.2.1 (hq'.symm ▸ h),
    heng' ▸ hwf.2.2.2.2.2⟩
  refine ⟨hwf', hcfg', ?_, ?_, ?_⟩
  · intro hassum
    have hass := hass256 (hassum e (.head _))
    have heof : e.answer.result % 2 ^ 64 = 256 := by omega
    monitor_step
    have hnot : ¬r.eng.io.txPos < r.eng.io.txLen := by omega
    simp only [hname, ↓reduceIte, heof, phaseOf, hc, hc', Io.phase, hnot]
    have := hwf.2.2.2.1.1.1
    have h256 : ¬(256 : Nat) < 256 := by omega
    by_cases h0 : r.eng.io.hdr = 0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Phase.read, h256]
    · by_cases h1 : r.eng.io.hdr = 1
      · simp only [h1, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte, Phase.read, h256]
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Phase.read, h256]
  · intro _ hassum
    have hass := hass256 (hassum e (.head _))
    have heof : e.answer.result % 2 ^ 64 = 256 := by omega
    monitor_step
    have howed : r.eng.io.owed = [] := Io.owed_nil r.eng.io htx
    simp only [Spec.Conn.step, Spec.Conn.read, hname, heof,
      ↓reduceIte, connOf, hc, hc', hserv', heng', howed, Bool.false_eq_true, ne_eq,
      not_true_eq_false, or_self]
  · intro hassum
    have hass := hass256 (hassum e (.head _))
    have heof : e.answer.result % 2 ^ 64 = 256 := by omega
    have hmem : ⟨.toServer, .eof⟩ ∈ Trace.Monitor.view kvPort .server [e] := by
      simp only [Trace.Monitor.view, List.filterMap_cons, List.filterMap_nil, kvPort, hname, heof,
        show ¬(256 : Nat) < 256 by decide, ↓reduceIte, Option.map_some, List.map_cons,
        List.map_nil, Trace.Role.msg, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_singleton]
    exact ⟨fun h => hq'.trans h, fun _ => .inr (.inr hmem),
      fun h => .inl (hq' ▸ h), fun _ => .inr (.inr hmem),
      by simp only [Spec.reads, Spec.readOf, hname, heof, show ¬(256 : Nat) < 256 by omega,
        and_false, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_nil, heng']⟩

private theorem act_post_feed_more {r r' : Server} {e : Event} {c : UInt64} {io' : Io}
    (hwf : r.Wf) (hc : r.closed = false) (htx : r.eng.io.txLen ≤ r.eng.io.txPos)
    (hq : r.quit = false) (hlt : c.toNat < 256)
    (hname : e.call.name = readName) (hans : c.toNat = e.answer.result % 2 ^ 64)
    (hfeed : feed.Post r.eng.io c.toUInt8 false io')
    (hcfg' : r'.cfg = r.cfg) (hserv' : r'.served = r.served) (hc' : r'.closed = false)
    (hq' : r'.quit = r.quit) (hs' : r'.eng.store = r.eng.store)
    (hrep' : r'.eng.rep = r.eng.rep) (hreq' : r'.eng.req = r.eng.req)
    (hio' : r'.eng.io = io') :
    StepRel r r' [e] := by
  have ⟨fbnd, htl, htp, _, f1, f2, fleft, _, h0, h1, h2⟩ := hfeed
  have htx' : ¬io'.txPos < io'.txLen := by omega
  have hwf' : r'.Wf := ⟨hs' ▸ hwf.1, hcfg' ▸ hwf.2.1, hcfg' ▸ hwf.2.2.1,
    ⟨hio' ▸ fbnd, hio' ▸ fleft, fun hl => absurd (hio' ▸ hl) htx'⟩,
    fun h => absurd (hq'.symm ▸ h) (hq ▸ Bool.false_ne_true),
    ⟨hrep' ▸ hwf.2.2.2.2.2.1, hreq' ▸ hwf.2.2.2.2.2.2.1, hreq' ▸ hwf.2.2.2.2.2.2.2⟩⟩
  have hfin := feed_input hwf.2.2.2.1.1 hfeed
  simp only [byte_of hlt, Bool.false_eq_true, ↓reduceIte] at hfin
  refine ⟨hwf', hcfg', ?_, ?_, ?_⟩
  · intro _
    monitor_step
    have hnot : ¬r.eng.io.txPos < r.eng.io.txLen := by omega
    have hcb : e.answer.result % 2 ^ 64 = c.toNat := hans.symm
    have hhdr := hwf.2.2.2.1.1.1
    simp only [hname, ↓reduceIte, hcb, phaseOf, hc, hc', Io.phase, hnot, hio', htx']
    by_cases hdr0 : r.eng.io.hdr = 0
    · obtain ⟨-, d1, d2⟩ := h0 hdr0
      simp only [hdr0, Nat.one_ne_zero, ↓reduceIte, Phase.read, hlt, d1, d2, byte_of hlt,
        Bool.false_eq_true]
    · by_cases hdr1 : r.eng.io.hdr = 1
      · obtain ⟨-, -⟩ := f1 hdr1
        by_cases hz : r.eng.io.lenHi * 256 + c.toUInt8.toNat = 0
        · exact absurd ((h1 hdr1).1 hz) (by decide)
        · obtain ⟨-, d1, d2⟩ := (h1 hdr1).2 hz
          have hz' : r.eng.io.lenHi * 256 + c.toNat ≠ 0 := by rwa [← byte_of hlt]
          simp only [hdr1, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Phase.read, hlt, hz', d1, d2, byte_of hlt,
            Bool.false_eq_true]
      · have hdr2 : r.eng.io.hdr = 2 := by omega
        by_cases hl1 : r.eng.io.left ≤ 1
        · exact absurd ((h2 hdr2).1 hl1) (by decide)
        · obtain ⟨-, d1, d2⟩ := (h2 hdr2).2 (by omega)
          simp only [hdr0, hdr1, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
            ↓reduceIte, Phase.read, hlt, hl1, d1, d2, Bool.false_eq_true]
  · intro _ _
    monitor_step
    have hcb : e.answer.result % 2 ^ 64 = c.toNat := hans.symm
    have howed : r.eng.io.owed = [] := Io.owed_nil r.eng.io htx
    have howed' : io'.owed = [] := Io.owed_nil io' (by omega)
    simp only [Spec.Conn.step, Spec.Conn.read, hname, hcb, hlt, show c.toNat ≠ 256 by omega,
      ↓reduceIte, connOf, hc, hc', hs', hserv', hio', howed, howed', hfin, Bool.false_eq_true,
      ne_eq, not_true_eq_false, or_self]
  · intro _
    have hcb : e.answer.result % 2 ^ 64 = c.toNat := hans.symm
    refine ⟨fun h => hq'.trans h, fun h => absurd (hc' ▸ h) Bool.false_ne_true,
      fun h => .inl (hq' ▸ h), fun h => absurd h (close_not_mem_view_read hname (by omega)),
      by simp only [Spec.reads, Spec.readOf, hname, hcb, hlt, and_self, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil,
        Spec.Split.feed, hfin, hio']⟩

private theorem act_post_feed_last {r r' : Server} {e : Event} {c : UInt64} {io1 : Io}
    {eng2 : Engine} {served2 : UInt64} {q2 : Bool}
    (hwf : r.Wf) (hc : r.closed = false) (htx : r.eng.io.txLen ≤ r.eng.io.txPos)
    (hq : r.quit = false) (hlt : c.toNat < 256)
    (hname : e.call.name = readName) (hans : c.toNat = e.answer.result % 2 ^ 64)
    (hfeed : feed.Post r.eng.io c.toUInt8 true io1)
    (hserve : serve.Post { r.eng with io := io1 } r.cfg served2 q2 eng2)
    (hs : served2.toNat =
      if r.served.toNat < Spec.countMax then r.served.toNat + 1 else r.served.toNat)
    (hcfg' : r'.cfg = r.cfg) (hserv' : r'.served = served2) (hc' : r'.closed = false)
    (hq' : r'.quit = q2) (heng' : r'.eng = eng2) :
    StepRel r r' [e] := by
  have ⟨fbnd, htl, htp, _, f1, f2, fleft, f0, h0, h1, h2⟩ := hfeed
  obtain ⟨sbnd, sinv, srep, stxp, sfr, shdr, slh, sans, squit⟩ := hserve
  have hhdr1 : io1.hdr = 0 := f0 rfl
  have hhdr2 : eng2.io.hdr = 0 := by simp only [hhdr1] at shdr; exact shdr
  have htx2 : eng2.io.txPos < eng2.io.txLen := by have := sfr.1; omega
  have hlt2 : 0 < eng2.io.txLen := stxp ▸ htx2
  have hwf' : r'.Wf := ⟨heng' ▸ sinv, hcfg' ▸ hwf.2.1, hcfg' ▸ hwf.2.2.1,
    ⟨heng' ▸ sbnd, fun h => absurd (heng' ▸ h) (by omega),
      fun _ => ⟨heng' ▸ hhdr2, heng' ▸ sfr⟩⟩,
    fun _ => heng' ▸ hhdr2, heng' ▸ srep⟩
  have hfin := feed_input hwf.2.2.2.1.1 hfeed
  simp only [byte_of hlt, ↓reduceIte] at hfin
  refine ⟨hwf', hcfg', ?_, ?_, ?_⟩
  · intro _
    monitor_step
    have hnot : ¬r.eng.io.txPos < r.eng.io.txLen := by omega
    have hcb : e.answer.result % 2 ^ 64 = c.toNat := hans.symm
    have hhdr := hwf.2.2.2.1.1.1
    simp only [hname, ↓reduceIte, hcb, phaseOf, hc, hc', Io.phase, hnot, heng', stxp, hlt2]
    by_cases hdr0 : r.eng.io.hdr = 0
    · exact absurd (h0 hdr0).1 (by decide)
    · by_cases hdr1 : r.eng.io.hdr = 1
      · by_cases hz : r.eng.io.lenHi * 256 + c.toUInt8.toNat = 0
        · have hz' : r.eng.io.lenHi * 256 + c.toNat = 0 := by rwa [← byte_of hlt]
          simp only [hdr1, Nat.one_ne_zero, ↓reduceIte, Phase.read, hlt, hz', Bool.false_eq_true]
        · exact absurd ((h1 hdr1).2 hz).1 (by decide)
      · have hdr2 : r.eng.io.hdr = 2 := by omega
        by_cases hl1 : r.eng.io.left ≤ 1
        · simp only [hdr0, hdr1, ↓reduceIte, Phase.read, hlt, hl1, Bool.false_eq_true]
        · exact absurd ((h2 hdr2).2 (by omega)).1 (by decide)
  · intro hcfg _
    monitor_step
    have howed : r.eng.io.owed = [] := Io.owed_nil r.eng.io htx
    have hmax : r.cfg.maxKey.toNat = 16 ∧ r.cfg.maxVal.toNat = 32 := by
      simp only [hcfg, cfg0, UInt64.reduceToNat, and_self]
    obtain ⟨hafter, howed2⟩ := sans hmax.1 hmax.2
    have hserveFrame : (⟨r.eng.store.view, r.served.toNat⟩ : Spec.Model).serveFrame
        io1.flen (bytesOf io1.rx io1.got) =
        ⟨⟨eng2.store.view, served2.toNat⟩,
          ((⟨r.eng.store.view, served2.toNat⟩ : Spec.Model).answerFrame io1.flen
            (bytesOf io1.rx io1.got)).response⟩ := by
      cases hsf : (⟨r.eng.store.view, served2.toNat⟩ : Spec.Model).answerFrame io1.flen
          (bytesOf io1.rx io1.got) with
      | mk after_s resp_s =>
        simp only [hsf] at hafter
        simp only [Spec.Model.serveFrame, Spec.Model.receive, ← hs, hsf, hafter]
    have hin2 : eng2.io.input = .idle := by simp only [Io.input, hhdr2, ↓reduceIte]
    simp only [Spec.Conn.step, Spec.Conn.read, hname, hans.symm, hlt, show c.toNat ≠ 256 by omega,
      ↓reduceIte, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, connOf, hc, hc',
      hserv', heng', howed, hfin, hserveFrame, howed2, hin2]
  · intro _
    refine ⟨fun h => absurd (hq ▸ h) Bool.false_ne_true,
      fun h => absurd (hc' ▸ h) Bool.false_ne_true, ?_,
      fun h => absurd h (close_not_mem_view_read hname (by omega)), ?_⟩
    · intro hq2
      right
      have hqf := squit (hq' ▸ hq2)
      simp only [Spec.reads, Spec.readOf, hname, hans.symm, hlt, and_self, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Spec.hasQuitFrom, hfin, hqf,
        Bool.true_or]
    · have hin2 : eng2.io.input = .idle := by simp only [Io.input, hhdr2, ↓reduceIte]
      simp only [Spec.reads, Spec.readOf, hname, hans.symm, hlt, and_self, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil,
        Spec.Split.feed, hfin, hin2, heng']

private theorem feed_post_false {io io1 : Io} {c : UInt8} {b : Bool}
    (hf : feed.Post io c b io1) (hb : ¬b = true) : feed.Post io c false io1 := by
  cases b
  · exact hf
  · exact absurd rfl hb

private theorem bool_false {b : Bool} (h : ¬b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

private theorem kvStep_step_of {r s1 s2 : Server} {w0 w1 : World} {e : Event}
    (hs1 : s1.Wf ∧ s1.cfg = r.cfg)
    (hw1 : Trace.Always readByte.Assumption w1 →
      protocol.run (phaseOf r) w1 = some (phaseOf s1))
    (hc1 : r.cfg = cfg0 → Trace.Always readByte.Assumption w1 →
      (Spec.wire 0).run (connOf r) w1 = some (connOf s1))
    (he1 : Trace.Always readByte.Assumption w1 → r.StepEnds s1 w1)
    (hstep : StepRel s1 s2 [e]) :
    (s2.Wf ∧ s2.cfg = r.cfg) ∧ ∃ events, (w0 ++ w1) ++ [e] = w0 ++ events ∧
      (Trace.Always readByte.Assumption events →
        protocol.run (phaseOf r) events = some (phaseOf s2)) ∧
      (r.cfg = cfg0 → Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (connOf r) events = some (connOf s2)) ∧
      (Trace.Always readByte.Assumption events → r.StepEnds s2 events) := by
  obtain ⟨hwf2, hcfg2, hp2, hwire2, he2⟩ := hstep
  refine ⟨⟨hwf2, hcfg2.trans hs1.2⟩, w1 ++ [e], List.append_assoc _ _ _, fun hass => ?_,
    fun hcfg hass => ?_, fun hass => ?_⟩
  · rw [Trace.always_append] at hass
    rw [Trace.Monitor.run_append, hw1 hass.1]
    exact hp2 hass.2
  · rw [Trace.always_append] at hass
    rw [Trace.Monitor.run_append, hc1 hcfg hass.1]
    exact hwire2 (hs1.2.symm ▸ hcfg) hass.2
  · rw [Trace.always_append] at hass
    exact stepEnds_trans (he1 hass.1) (he2 hass.2)

-- perform four actions, so that a step reads or writes up to four bytes; the loop's clause carries
-- each action's precondition to the next and both monitors' runs over the events so far
set_option mp.autoProve false in
public mp def kvStep (r : &mut Server) (io : &Cap "stdio") (proc : &Cap "proc")
    effects [stdio, proc] events [stdio ≤ 8, proc ≤ 8] requires r.Wf
    ensures r'.Wf ∧ r'.cfg = r.cfg ∧
      (Trace.Always readByte.Assumption events →
        protocol.run (phaseOf r) events = some (phaseOf r')) ∧
      (r.cfg = cfg0 → Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (connOf r) events = some (connOf r')) ∧
      (Trace.Always readByte.Assumption events → r.StepEnds r' events) :
    Unit := do
  for _ in 0...<actsPerStep invariant _ _ => r'.Wf ∧ r'.cfg = r.cfg ∧
      (Trace.Always readByte.Assumption events →
        protocol.run (phaseOf r) events = some (phaseOf r')) ∧
      (r.cfg = cfg0 → Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (connOf r) events = some (connOf r')) ∧
      (Trace.Always readByte.Assumption events → r.StepEnds r' events) do
    if r.closed then
      let _ := exit 0
    else if r.eng.io.txPos < r.eng.io.txLen then
      let _ := putByte r.eng.io.tx[r.eng.io.txPos]
      r.eng.io.txPos := r.eng.io.txPos + 1
    else if r.quit then
      let _ := exit 0
      r.closed := true
    else
      let c := readByte stdinFd
      if c ≥ endOfInput then
        r.closed := true
      else
        let last := feed (&mut r.eng.io) c.toUInt8
        if last then
          r.served := if r.served < servedMax then r.served + 1 else r.served
          r.quit := serve (&mut r.eng) (&r.cfg) r.served

mp prove kvStep by
  intro __mp_ctx _ __mp_w r _
  have hexit := exit_triple __mp_ctx
  have hput := putByte_triple __mp_ctx
  have hread := readByte_triple __mp_ctx
  mp_vcgen [Millipede.Spec.bind_ite, hexit, hput, hread, -Millipede.Loop.runWith_spec]
  case loop_entry =>
    exact ⟨⟨h_pre, rfl⟩, [], (List.append_nil _).symm, fun _ => rfl, fun _ _ => rfl,
      fun _ => stepEnds_rfl r⟩
  case loop_exit =>
    obtain ⟨⟨hwf, hcfg⟩, events, hev, hp, hwire, he⟩ := hinv
    exact ⟨events, hev, hwf, hcfg, hp, hwire, he⟩
  mp_case pre =>
    simp only [feed.Pre, serve.Pre] at *
    first | exact ⟨hinv.1.1.2.2.2.1.1, hinv.1.1.2.2.2.1.2.1⟩ |
      exact ⟨hinv.1.1.1, hinv.1.1.2.1, hinv.1.1.2.2.1, h_feed.1, hinv.1.1.2.2.2.2.2⟩
  mp_case obligation =>
    have := hinv.1.1.2.2.2.1.1.2.2.2.2.2.2
    try simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      UInt64.reduceToNat, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound,
      UInt64.toNat_one] at *
    try unfold sizeMax at *
    first | omega | (exfalso; omega)
  all_goals
    obtain ⟨⟨hwf, hcfg1⟩, w1, hw1_eq, hp1, hwire1, he1⟩ := hinv
    mp_split_hyps
    subst_vars
    try have hc_f : _ = false := bool_false h_else
    try have hq_f : _ = false := bool_false h_else_3
    refine kvStep_step_of ⟨hwf, hcfg1⟩ hp1 hwire1 he1 ?_
  case loop_step.then =>
    exact act_post_closed hwf h_then (by assumption)
  case loop_step.else.then =>
    simp only [decide_eq_true_eq] at h_then
    exact act_post_put hwf hc_f h_then rfl (by assumption) (by assumption)
      rfl rfl hc_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  case loop_step.else.else.then =>
    simp only [decide_eq_true_eq] at h_else_2
    exact act_post_quit hwf hc_f (by omega) h_then (by assumption) rfl rfl rfl rfl rfl
  case loop_step.else.else.else.then =>
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h_else_2 h_then
    exact act_post_eof hwf hc_f (by omega) hq_f h_then (by assumption)
      (by assumption) (by assumption) rfl rfl rfl rfl rfl
  case loop_step.else.else.else.else.else =>
    simp only [decide_eq_true_eq] at h_else_2
    exact act_post_feed_more hwf hc_f (by omega) hq_f (by assumption) (by assumption)
      (by assumption) (feed_post_false h_feed h_else_5) rfl rfl hc_f rfl rfl rfl rfl rfl
  case loop_step.else.else.else.else.then.then =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_else_2 h_then_2
    refine act_post_feed_last hwf hc_f (by omega) hq_f (by assumption) (by assumption)
      (by assumption) h_feed h_serve ?_ rfl rfl hc_f rfl rfl
    simp only [Spec.countMax, h_then_2, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  case loop_step.else.else.else.else.then.else =>
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h_else_2 h_else_5
    refine act_post_feed_last hwf hc_f (by omega) hq_f (by assumption) (by assumption)
      (by assumption) h_feed h_serve ?_ rfl rfl hc_f rfl rfl
    simp only [Spec.countMax, h_else_5, ↓reduceIte]

-- set the server up and write the first byte of the greeting
set_option mp.autoProve false in
public mp def kvInit (r : &mut Server) (io : &Cap "stdio") effects [stdio] events [stdio ≤ 1]
    ensures r'.Wf ∧ r'.cfg = cfg0 ∧
      (Trace.Always readByte.Assumption events →
        protocol.run .owed events = some (phaseOf r')) ∧
      (Trace.Always readByte.Assumption events →
        (Spec.wire 0).run (Spec.Conn.start r.served.toNat) events = some (connOf r')) ∧
      r'.closed = false ∧ r'.quit = false ∧
      ⟨.toClient, .close⟩ ∉ Trace.Monitor.view kvPort .server events :
    Unit := do
  r.cfg := ⟨16, 32⟩
  r.closed := false
  r.quit := false
  Store.clear (&mut r.eng.store)
  r.eng.req.klen := 0
  r.eng.req.vlen := 0
  r.eng.rep.vlen := 0
  r.eng.io := ⟨0, 0, 0, 0, 0, r.eng.io.rx,
    #v[0, 10, 0, 0, 0, 0, 0, 0, 3, 107, 118, 49] ++ .replicate 52 0, 12, 1⟩
  let _ := putByte 0

private theorem kvInit_post_of {r r' : Server} {s : Store} {e : Event} {w : World}
    {width : Core.Width}
    (hstore : r'.eng.store = s) (hclear : Store.clear.Post r.eng.store () s)
    (hqk : r'.eng.req.klen = 0) (hqv : r'.eng.req.vlen = 0) (hrep : r'.eng.rep.vlen = 0)
    (hcfg : r'.cfg = cfg0) (hserv : r'.served = r.served)
    (hc : r'.closed = false) (hq : r'.quit = false)
    (hhdr : r'.eng.io.hdr = 0) (hlh : r'.eng.io.lenHi = 0) (hlft : r'.eng.io.left = 0)
    (hfl : r'.eng.io.flen = 0) (hgt : r'.eng.io.got = 0)
    (htp : r'.eng.io.txPos = 1) (htl : r'.eng.io.txLen = 12)
    (hwr : written (r'.eng.io.tx.toList.map UInt8.toNat) r'.eng.io.txLen =
      encodeResp 0 0 [107, 118, 49])
    (he : e.call.name = putName) (hargs : e.call.args = [(0 : UInt8).toNat]) :
    kvInit.Post r () r' w [e] width := by
  obtain ⟨hinv, hview⟩ := hclear
  have hfr :
      (r'.eng.io.tx[0]'idx0).toNat * 256 + (r'.eng.io.tx[1]'idx1).toNat + 2 = r'.eng.io.txLen := by
    have hwr_b : written r'.eng.io.tx.toList r'.eng.io.txLen =
        encodeRespBytes 0 0 [107, 118, 49] := by
      have hrb := encodeResp_bytes 0 0 [107, 118, 49]
      simp only [List.map_cons, List.map_nil, UInt8.reduceToNat] at hrb
      have hw' : (written r'.eng.io.tx.toList r'.eng.io.txLen).map UInt8.toNat =
          (encodeRespBytes 0 0 [107, 118, 49]).map UInt8.toNat := by
        simpa only [written, List.map_take, hrb] using hwr
      exact Codec.list_map_u8_inj hw'
    exact framed_of_written hwr_b (by simp only [htl, List.length_cons, List.length_nil])
  have htx0 : (r'.eng.io.tx[0]'idx0).toNat = (0 : UInt8).toNat := by
    have h0 := congrArg (·[0]?) hwr
    simp only [written, htl, encodeResp, encodeRespBytes, Parser.fmtBE, Parser.fmtU8, encodeBE,
      List.getElem?_take, Nat.zero_lt_succ, ↓reduceIte, List.getElem?_map, Vector.getElem?_toList,
      getElem?_pos, Option.map_some, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      Option.some.injEq] at h0
    exact h0
  have hbnd : r'.eng.io.Bounds :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hwf_io : r'.eng.io.Wf :=
    ⟨hbnd, fun h => absurd (h.symm.trans hhdr) (by decide), fun _ => ⟨hhdr, by omega, hfr⟩⟩
  have hwf : r'.Wf :=
    ⟨hstore ▸ hinv, by simp only [hcfg, cfg0, UInt64.reduceToNat]; decide,
      by simp only [hcfg, cfg0, UInt64.reduceToNat]; decide, hwf_io, fun _ => hhdr,
      ⟨by simp only [hrep]; decide, by simp only [hqk]; decide, by simp only [hqv]; decide⟩⟩
  have hdrop0 : (r'.eng.io.tx.toList.take r'.eng.io.txLen).map UInt8.toNat =
      (r'.eng.io.tx[0]'idx0).toNat :: r'.eng.io.owed := by
    have h1 : 1 ≤ (r'.eng.io.tx.toList.take r'.eng.io.txLen).length := by
      simp only [List.length_take, Vector.length_toList, htl]; decide
    have hcons := List.drop_eq_getElem_cons (i := 0) h1
    simp only [List.drop_zero, List.getElem_take, Vector.getElem_toList, Nat.zero_add] at hcons
    simp only [Io.owed, htp, ← List.map_cons]
    exact congrArg (List.map UInt8.toNat) hcons
  have howed_eq : Spec.greeting.encode = (r'.eng.io.tx[0]'idx0).toNat :: r'.eng.io.owed := by
    rw [← hdrop0]
    simpa only [Spec.greeting, Spec.Response.encode, Spec.Status.ok, written, List.map_take] using
      hwr.symm
  have hargs' : e.call.args = [(r'.eng.io.tx[0]'idx0).toNat] := htx0 ▸ hargs
  refine ⟨hwf, hcfg, fun _ => ?_, fun _ => ?_, hc, hq, fun hmem =>
    absurd hmem (close_not_mem_view_put he hargs')⟩
  · monitor_step
    simp only [he, hargs', show putName ≠ readName by decide, ↓reduceIte,
      List.length_singleton, List.headD_cons, phaseOf, hc, Bool.false_eq_true, Io.phase, htp, htl,
      show (1 : Nat) < 12 by decide, Nat.one_ne_zero, Phase.write, (r'.eng.io.tx[0]'idx0).toNat_lt]
  · monitor_step
    simp only [Spec.Conn.step, Spec.Conn.write, Spec.Conn.start, he, hargs',
      show putName ≠ readName by decide, ↓reduceIte, connOf, hstore, hview, hserv, hc, Io.input,
      hhdr, howed_eq]

mp prove kvInit by
  intro __mp_ctx _ __mp_w r
  have hput := putByte_triple __mp_ctx
  vcgen [kvInit, kvInit.Pre, kvInit.Post, hput]
  mp_name_vcs
  case pre.Millipede.Examples.Kv.Store.clear =>
    simp only [Store.clear.Pre]
  case post =>
    mp_split_hyps
    subst_vars
    refine ⟨[_], rfl, ?_⟩
    exact kvInit_post_of rfl ‹Store.clear.Post _ _ _›
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (by assumption) (by assumption)

mp program kv units [Millipede.Lib.Bytes, Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Mono, Millipede.Lib.Map, Millipede.Lib.Links,
  Millipede.Examples.Lru.LruCache, Millipede.Examples.Kv.KvProto, Millipede.Examples.Kv.KvStore]
  (root : Server) init kvInit step kvStep
  trace (fun r t => protocol.Conforms phaseOf r t ∧ r.Wf ∧ r.cfg = cfg0) invariant fun _ => True

/-- The program assumes of the world at least the contract of `readByte`. -/
public theorem assumed_reads {t : List Event} (assumed : Trace.Always kv.Assumed t) :
    Trace.Always readByte.Assumption t :=
  assumed.mono fun _ h => by simpa only [kv.Assumed] using h

/-- The program's trace invariant holds: `kvInit` moves the monitor from its start, where the
greeting is owed, and leaves the root well formed with its configuration set, and each step
moves the monitor on and keeps the root well formed and the configuration as it was. -/
public theorem kv_traceObligations : kv.TraceObligations where
  establishes _ _ _ _ _ assumed post :=
    ⟨Trace.Monitor.Conforms.init (post.2.2.1 (assumed_reads assumed)), post.1, post.2.1⟩
  preserves _ _ _ _ _ inv _ assumed post :=
    ⟨inv.1.step (post.2.2.1 (assumed_reads assumed)), post.1, post.2.1.trans inv.2.2⟩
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
      ⟨protocol.accepts_prefixClosed, ⟨protocol.start, rfl⟩,
        fun _ _ h => h.1.accepts⟩ contracts)
    meets starts

/-- The trace invariant maintaining `ServerEnds`: the protocol monitor and model monitor track the
trace, `Wf` and the initial configuration hold, and `closed`/`quit` track whether end-of-input or a
quit frame was reached. -/
@[expose] public def ServerEndsOk (r : Server) (t : List Event) : Prop :=
  protocol.Conforms phaseOf r t ∧ (∃ n, (Spec.wire n).Conforms connOf r t) ∧
  r.Wf ∧ r.cfg = cfg0 ∧
  (r.closed = true →
    r.quit = true ∨ ⟨.toServer, .eof⟩ ∈ Trace.Monitor.view kvPort .server t) ∧
  (r.quit = true → Spec.hasQuitFrame (Spec.reads t) = true) ∧
  ServerEnds t

/-- The trace invariant `ServerEndsOk` holds across `kvInit` and `kvStep`. -/
public theorem kv_ends_traces : Effect.ReactorTraces ⟨kvInit.Pre, kvInit.Post⟩
    ⟨kvStep.Pre, kvStep.Post⟩ kv.Assumed ServerEndsOk where
  establishes _ r _ _ _ assumed post := by
    obtain ⟨hwf, hcfg, hprot, hwire, hc, hq, hcl⟩ := post
    have hass := assumed_reads assumed
    have hpc := Trace.Monitor.Conforms.init (hprot hass)
    refine ⟨hpc, ⟨r.served.toNat, Trace.Monitor.Conforms.init
      ((Spec.wire_run _ 0 _ _).trans (hwire hass))⟩, hwf, hcfg,
      fun h => absurd (hc ▸ h) Bool.false_ne_true,
      fun h => absurd (hq ▸ h) Bool.false_ne_true,
      ⟨hpc.accepts, fun h => absurd h hcl⟩⟩
  preserves _ _ r' t step inv _ assumed post := by
    obtain ⟨hpc, ⟨n, hwire⟩, hwf, hcfg, hc, hq, -, hends⟩ := inv
    obtain ⟨hwf', hcfg', hprot, hwire', hends_step⟩ := post
    have hass := assumed_reads assumed
    have hpc_next := hpc.step (hprot hass)
    have hconforms_next := hwire.step ((Spec.wire_run n 0 _ _).trans (hwire' hcfg hass))
    obtain ⟨hstep_q, hstep_c, hstep_qf, hstep_cl, -⟩ := hends_step hass
    have hq_next : r'.quit = true → Spec.hasQuitFrame (Spec.reads (t ++ step)) = true := by
      intro hqr'
      rcases hstep_qf hqr' with hqr | hqf
      · exact Spec.hasQuitFrame_prefix
          ⟨Spec.reads step, (Spec.reads_append t step).symm⟩ (hq hqr)
      · have hs := Spec.wire_stream hwire
        rw [Spec.reads_append, Spec.hasQuitFrame_append, ← hs.2.2]
        simp only [connOf, hqf, Bool.or_true]
    have hc_next : r'.closed = true →
        r'.quit = true ∨
        ⟨.toServer, .eof⟩ ∈ Trace.Monitor.view kvPort .server (t ++ step) := by
      intro hcr'
      rcases hstep_c hcr' with hcr | hqr' | heof
      · rcases hc hcr with hqr | heof
        · exact .inl (hstep_q hqr)
        · exact .inr (by rw [Spec.view_append]; exact List.mem_append_left _ heof)
      · exact .inl hqr'
      · exact .inr (by rw [Spec.view_append]; exact List.mem_append_right _ heof)
    refine ⟨hpc_next, ⟨n, hconforms_next⟩, hwf', hcfg'.trans hcfg,
      hc_next, hq_next, hpc_next.accepts,
        fun hcl => ?_⟩
    simp only [Spec.view_append, List.mem_append] at hcl
    rcases hcl with hcl_t | hcl_step
    · rcases hends hcl_t with heof | hqf
      · exact .inl (by rw [Spec.view_append]; exact List.mem_append_left _ heof)
      · exact .inr (Spec.hasQuitFrame_prefix
          ⟨Spec.reads step, (Spec.reads_append t step).symm⟩ hqf)
    · rcases hstep_cl hcl_step with hcr | hqr' | heof
      · rcases hc hcr with hqr | heof
        · exact .inr (hq_next (hstep_q hqr))
        · exact .inl (by rw [Spec.view_append]; exact List.mem_append_left _ heof)
      · exact .inr (hq_next hqr')
      · exact .inl (by rw [Spec.view_append]; exact List.mem_append_right _ heof)
  enables _ _ inv := inv.2.2.1

open Link Sim in
/-- Where the headline theorem holds of `kv`, every prefix of the compiled server's trace ends
cleanly: the server closes its output only after reading end-of-input or completing a quit request
frame. -/
public theorem kv_ends {toolchain : Toolchain} {meaning : Oracle → Core.Env}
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
    ∀ trace, machine.PrefixTraces start trace → ServerEnds trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor kv_ends_traces
      ⟨serverEnds_prefixClosed, ⟨protocol.accepts_prefixClosed [] [] ⟨[], rfl⟩
        ⟨protocol.start, rfl⟩,
        fun h => by simp only [Trace.Monitor.view, List.filterMap_nil, List.flatten_nil,
          List.not_mem_nil] at h⟩,
        fun _ _ h => h.2.2.2.2.2.2⟩ contracts)
    meets starts

end Millipede.Examples.Kv

mp unit
