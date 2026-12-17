module

public import Millipede.Examples.Kv.KvProto

/-!
# The bytes of the key-value server as the model's responses

`KvModel` answers a stream of request bytes with `runFrames` over the frames that `split` cuts
from it. This module states the same over the events of the server, as the monitor `wire`. Its
state `Conn` holds the model, where the stream is within a request, and the bytes of the response
still owed. A read of a byte feeds it to the request being read, and the read of a request's last
byte serves the request and owes the encoding of its response. A write must be the next byte owed,
and no byte is read while one is owed. An exit comes between frames or after the end of input. The
monitor starts owing the greeting, with the model empty and a count of requests served that the
caller gives, since the server's counter only rises and a run starts from whatever it holds.

`wire_stream` reads a trace that the monitor accepts back as a stream: the bytes written, followed
by those still owed, are the greeting and the encodings of the model's responses to the frames of
the bytes read, in order.
-/

@[expose] public section

namespace Millipede.Examples.Kv.Spec

open Millipede.Lib

/-- The bytes of the frame of a response. -/
def Response.encode (r : Response) : List Nat := encodeResp r.status r.id r.val

/-- The response the server owes the client before it reads: identifier 0 and the value `kv1`. -/
def greeting : Response := ⟨Status.ok, 0, [107, 118, 49]⟩

/-- A connection between events, as the model sees it. This is proof-only data. -/
structure Conn where
  /-- the model after the requests served -/
  model : Model
  /-- where the stream of requests is -/
  input : Input
  /-- the bytes of the response not yet written -/
  owed : List Nat
  /-- whether input has ended or the server has exited -/
  closed : Bool

/-- The connection after the server reads `x`, a byte or 256 at the end of input. -/
def Conn.read (c : Conn) (x : Nat) : Option Conn :=
  if c.closed ∨ c.owed ≠ [] then none
  else if x = 256 then some { c with closed := true }
  else if x < 256 then
    match c.input.feed x with
    | .more input => some { c with input := input }
    | .frame len kept =>
      some ⟨(c.model.serveFrame len kept).after, .idle,
        (c.model.serveFrame len kept).response.encode, false⟩
  else none

/-- The connection after the server writes `b`, which must be the next byte owed. -/
def Conn.write (c : Conn) (b : Nat) : Option Conn :=
  match c.closed, c.owed with
  | false, x :: rest => if x = b then some { c with owed := rest } else none
  | _, _ => none

/-- The connection after the server exits, between frames or after the end of input. -/
def Conn.exit (c : Conn) : Option Conn :=
  if c.closed ∨ (c.owed = [] ∧ c.input.isIdle) then some { c with closed := true } else none

/-- The connection after an event of the server. -/
def Conn.step (c : Conn) (e : Event) : Option Conn :=
  if e.call.name = readName then c.read (e.answer.result % 2 ^ 64)
  else if e.call.name = putName then
    match e.call.args with
    | [b] => c.write b
    | _ => none
  else if e.call.name = .syscall 60 then c.exit
  else none

/-- The connection before any event, with `served` requests counted: the greeting is owed. -/
def Conn.start (served : Nat) : Conn := ⟨⟨[], served⟩, .idle, greeting.encode, false⟩

/-- The model's protocol as a monitor, from a count of `served` requests. -/
def wire (served : Nat) : Trace.Monitor Conn := ⟨Conn.start served, Conn.step⟩

/-- The monitor's run from a state does not read the count it starts from. -/
theorem wire_run (n m : Nat) (c : Conn) (t : List Event) : (wire n).run c t = (wire m).run c t := by
  induction t generalizing c with
  | nil => rfl
  | cons e t ih => simp only [Trace.Monitor.run_cons, ih]; rfl

/-! ## The stream of a trace -/

/-- The byte an event reads, if it reads one before the end of input. -/
def readOf (e : Event) : List Nat :=
  if e.call.name = readName ∧ e.answer.result % 2 ^ 64 < 256 then [e.answer.result % 2 ^ 64]
  else []

/-- The byte an event writes, if it writes one. -/
def wroteOf (e : Event) : List Nat :=
  if e.call.name = readName then []
  else if e.call.name = putName then
    match e.call.args with
    | [b] => [b]
    | _ => []
  else []

/-- The bytes a trace reads. -/
def reads (t : List Event) : List Nat := t.flatMap readOf

/-- The bytes a trace writes. -/
def writes (t : List Event) : List Nat := t.flatMap wroteOf

/-- The model's run on the frames of the bytes `t` reads, from a count of `served` requests. -/
def runOf (served : Nat) (t : List Event) : Run := runFrames ⟨[], served⟩ (split (reads t)).frames

/-- The connection `c` after the trace `t` is the model's run on the bytes `t` reads: the bytes
written and then those owed are the greeting and the responses, the model is the run's, and the
place in the stream is where the bytes read end. -/
def Streams (served : Nat) (t : List Event) (c : Conn) : Prop :=
  writes t ++ c.owed = greeting.encode ++ (runOf served t).responses.flatMap Response.encode ∧
    c.model = (runOf served t).after ∧ c.input = (split (reads t)).input

/-- The frames of a stream one byte longer. -/
theorem split_append (l : List Nat) (x : Nat) : split (l ++ [x]) = (split l).feed x := by
  simp [split, List.foldl_append]

/-- The run on one more frame answers it after the others. -/
theorem runFrames_append (m : Model) (fs : List Frame) (f : Frame) :
    runFrames m (fs ++ [f]) = ⟨(runFrames m fs).responses ++
      [((runFrames m fs).after.serveFrame f.len f.kept).response],
      ((runFrames m fs).after.serveFrame f.len f.kept).after⟩ := by
  simp [runFrames, runWith_append, runWith]

/-- An event that the monitor accepts keeps the connection the model's run on the trace. -/
theorem Streams.step {served : Nat} {t : List Event} {c c' : Conn} {e : Event}
    (hs : Streams served t c) (h : c.step e = some c') : Streams served (t ++ [e]) c' := by
  obtain ⟨hw, hm, hi⟩ := hs
  have hreads : reads (t ++ [e]) = reads t ++ readOf e := by simp [reads]
  have hwrites : writes (t ++ [e]) = writes t ++ wroteOf e := by simp [writes]
  unfold Conn.step at h
  split at h
  · -- a read, which comes only when nothing is owed
    rename_i hr
    have hw0 : wroteOf e = [] := by simp [wroteOf, hr]
    unfold Conn.read at h
    split at h
    · contradiction
    rename_i hopen
    have hc : c.owed = [] := by
      simp only [not_or, ne_eq, Decidable.not_not] at hopen
      exact hopen.2
    split at h
    · -- the end of input closes the connection and reads nothing
      cases h
      have hr0 : readOf e = [] := by simp [readOf, *]
      exact ⟨by simpa [hwrites, hw0, runOf, hreads, hr0] using hw,
        by simpa [runOf, hreads, hr0] using hm, by simpa [hreads, hr0] using hi⟩
    split at h
    · rename_i hx
      have hr1 : readOf e = [e.answer.result % 2 ^ 64] := by simp [readOf, hr, hx]
      have hsplit : split (reads (t ++ [e])) =
          (split (reads t)).feed (e.answer.result % 2 ^ 64) := by
        rw [hreads, hr1, split_append]
      split at h
      · -- a byte within a request
        rename_i input hfeed
        cases h
        have hf : split (reads (t ++ [e])) = ⟨(split (reads t)).frames, input⟩ := by
          rw [hsplit, Split.feed, ← hi, hfeed]
        have hrun : runOf served (t ++ [e]) = runOf served t := by simp only [runOf, hf]
        exact ⟨by rw [hwrites, hw0, hrun]; simpa [hc] using hw, by rw [hrun]; exact hm,
          by rw [hf]⟩
      · -- the last byte of a request serves it and owes its response
        rename_i len kept hfeed
        cases h
        have hf : split (reads (t ++ [e])) =
            ⟨(split (reads t)).frames ++ [⟨len, kept⟩], .idle⟩ := by
          rw [hsplit, Split.feed, ← hi, hfeed]
        have hrun : runOf served (t ++ [e]) = ⟨(runOf served t).responses ++
            [((runOf served t).after.serveFrame len kept).response],
            ((runOf served t).after.serveFrame len kept).after⟩ := by
          simp only [runOf, hf, runFrames_append]
        refine ⟨?_, ?_, by rw [hf]⟩
        · rw [hwrites, hw0, hrun, List.append_nil]
          rw [hc, List.append_nil] at hw
          simp [hw, hm]
        · rw [hrun, hm]
    · contradiction
  split at h
  · -- a write of the next byte owed
    rename_i hr hp
    have hr0 : readOf e = [] := by simp [readOf, hr]
    split at h
    · rename_i b hargs
      have hw1 : wroteOf e = [b] := by simp [wroteOf, hp, hargs]
      unfold Conn.write at h
      split at h
      · rename_i x rest hclosed howed
        split at h
        · cases h
          rename_i hx
          subst hx
          refine ⟨?_, by simpa [runOf, hreads, hr0] using hm, by simpa [hreads, hr0] using hi⟩
          rw [howed] at hw
          simpa [hwrites, hw1, runOf, hreads, hr0] using hw
        · contradiction
      · contradiction
    · contradiction
  split at h
  · -- an exit changes nothing but the close
    rename_i hr hp hx
    have hr0 : readOf e = [] := by simp [readOf, hr]
    have hw0 : wroteOf e = [] := by simp [wroteOf, hr, hp]
    unfold Conn.exit at h
    split at h
    · cases h
      exact ⟨by simpa [hwrites, hw0, runOf, hreads, hr0] using hw,
        by simpa [runOf, hreads, hr0] using hm, by simpa [hreads, hr0] using hi⟩
    · contradiction
  · contradiction

/-- **A trace that the monitor accepts is the model's run on the bytes it reads.** The bytes the
server has written, followed by those it still owes, are the greeting and the encodings of the
model's responses to the frames of the bytes it has read, in order. -/
theorem wire_stream {served : Nat} {t : List Event} {c : Conn}
    (h : (wire served).run (wire served).start t = some c) : Streams served t c := by
  obtain ⟨l, rfl⟩ : ∃ l, t = l.reverse := ⟨t.reverse, by simp⟩
  induction l generalizing c with
  | nil =>
    cases h
    simp [Streams, wire, Conn.start, writes, reads, runOf, split, runFrames, runWith]
  | cons e l ih =>
    rw [List.reverse_cons, Trace.Monitor.run_append] at h
    rw [List.reverse_cons]
    cases h0 : (wire served).run (wire served).start l.reverse with
    | none => simp [h0] at h
    | some c0 =>
      simp only [h0, Option.bind_some, Trace.Monitor.run_cons, Trace.Monitor.run_nil] at h
      cases hs : Conn.step c0 e with
      | none => simp [wire, hs] at h
      | some c1 =>
        simp only [wire, hs, Option.bind_some, Option.some.injEq] at h
        subst h
        exact (ih h0).step hs

@[simp] theorem reads_nil : reads [] = [] := rfl
@[simp] theorem reads_append (a b : List Event) : reads (a ++ b) = reads a ++ reads b := by
  simp [reads]

@[simp] theorem writes_nil : writes [] = [] := rfl
@[simp] theorem writes_append (a b : List Event) : writes (a ++ b) = writes a ++ writes b := by
  simp [writes]

@[simp] theorem view_nil (port : Event → Option (List (Trace.Port Trace.Chunk)))
    (role : Trace.Role) : Trace.Monitor.view port role [] = [] := rfl

@[simp] theorem view_append (port : Event → Option (List (Trace.Port Trace.Chunk)))
    (role : Trace.Role) (a b : List Event) :
    Trace.Monitor.view port role (a ++ b) =
      Trace.Monitor.view port role a ++ Trace.Monitor.view port role b := by
  simp [Trace.Monitor.view, List.filterMap_append]

/-- Whether a request frame decoded as a valid quit request. -/
def isQuitFrame (f : Frame) : Bool :=
  f.len ≤ frameMax &&
    match decode f.kept with
    | .ok q => q.op == 5
    | .error _ => false

/-- Whether feeding bytes `bs` from stream state `input` completes a quit request frame. -/
def hasQuitFrom (input : Input) : List Nat → Bool
  | [] => false
  | c :: rest =>
    match input.feed c with
    | .more next => hasQuitFrom next rest
    | .frame len kept => isQuitFrame ⟨len, kept⟩ || hasQuitFrom .idle rest

/-- Whether any complete frame in `bs` is a quit request. -/
def hasQuitFrame (bs : List Nat) : Bool := hasQuitFrom .idle bs

private theorem foldl_split_input (fs : List Frame) (inp : Input) (bs : List Nat) :
    (bs.foldl Split.feed ⟨fs, inp⟩).input = (bs.foldl Split.feed ⟨[], inp⟩).input := by
  induction bs generalizing fs inp with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons, Split.feed]
    cases inp.feed c <;> simp only [ih]

theorem hasQuitFrom_append (inp : Input) (a b : List Nat) :
    hasQuitFrom inp (a ++ b) =
      (hasQuitFrom inp a || hasQuitFrom (a.foldl Split.feed ⟨[], inp⟩).input b) := by
  induction a generalizing inp with
  | nil => simp [hasQuitFrom]
  | cons c rest ih =>
    simp only [List.cons_append, hasQuitFrom, List.foldl_cons, Split.feed]
    cases inp.feed c with
    | more next =>
      simp only [ih]
    | frame len kept =>
      simp only [ih, Bool.or_assoc, foldl_split_input]

theorem hasQuitFrame_append (a b : List Nat) :
    hasQuitFrame (a ++ b) = (hasQuitFrame a || hasQuitFrom (split a).input b) :=
  hasQuitFrom_append .idle a b

theorem hasQuitFrame_prefix {p bs : List Nat} (hp : p <+: bs) (hq : hasQuitFrame p = true) :
    hasQuitFrame bs = true := by
  obtain ⟨r, rfl⟩ := hp
  simp [hasQuitFrame_append, hq]

/-- No proper prefix of `bs` already completes a quit request frame. -/
def NoBytesAfterQuit (bs : List Nat) : Prop :=
  ∀ p, p <+: bs → hasQuitFrame p = true → p = bs

theorem noBytesAfterQuit_of_false {bs : List Nat} (h : hasQuitFrame bs = false) :
    NoBytesAfterQuit bs := by
  intro p hp hq
  have := hasQuitFrame_prefix hp hq
  simp [h] at this

private theorem prefix_append_singleton {p bs : List Nat} {c : Nat}
    (hp : p <+: bs ++ [c]) : p <+: bs ∨ p = bs ++ [c] := by
  induction p generalizing bs with
  | nil => left; simp
  | cons x xs ih =>
    obtain ⟨r, hr⟩ := hp
    cases bs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
      cases xs with
      | nil => right; simp [hr.1]
      | cons _ _ => simp at hr
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hr
      rcases ih ⟨r, hr.2⟩ with ⟨r', hr'⟩ | heq
      · left; exact ⟨r', by simp [hr.1, hr']⟩
      · right; simp [hr.1, heq]

theorem noBytesAfterQuit_append_single {bs : List Nat} {c : Nat} (h : hasQuitFrame bs = false) :
    NoBytesAfterQuit (bs ++ [c]) := by
  intro p hp hq
  rcases prefix_append_singleton hp with hp' | rfl
  · have := hasQuitFrame_prefix hp' hq
    simp [h] at this
  · rfl

theorem eq_of_prefix_quit {a b : List Nat} (hp : a <+: b) (ha : hasQuitFrame a = true)
    (hb : NoBytesAfterQuit b) : a = b :=
  hb a hp ha

/-- The byte payloads of a list of stream messages. -/
def chunkBytes (ms : List (Trace.Msg Trace.Chunk)) : List Nat :=
  ms.flatMap fun m => match m.payload with | .byte v => [v] | _ => []

@[simp] theorem chunkBytes_nil : chunkBytes [] = [] := rfl
@[simp] theorem chunkBytes_append (a b : List (Trace.Msg Trace.Chunk)) :
    chunkBytes (a ++ b) = chunkBytes a ++ chunkBytes b := by
  simp [chunkBytes]

@[simp] theorem dataOf_append (data : Trace.Chunk → Bool) (a b : List (Trace.Msg Trace.Chunk)) :
    Trace.Monitor.dataOf data (a ++ b) =
      Trace.Monitor.dataOf data a ++ Trace.Monitor.dataOf data b := by
  simp [Trace.Monitor.dataOf, List.filter_append]

@[simp] theorem along_append (dir : Trace.Dir) (a b : List (Trace.Msg Trace.Chunk)) :
    Trace.along dir (a ++ b) = Trace.along dir a ++ Trace.along dir b := by
  simp [Trace.along, List.filter_append]

theorem view_cons (port : Event → Option (List (Trace.Port Trace.Chunk)))
    (role : Trace.Role) (e : Event) (rest : List Event) :
    Trace.Monitor.view port role (e :: rest) =
      Trace.Monitor.view port role [e] ++ Trace.Monitor.view port role rest := by
  rw [← List.singleton_append, view_append]

private theorem chunkBytes_single_toServer_server (e : Event) :
    chunkBytes (Trace.along .toServer (Trace.Monitor.dataOf Trace.Chunk.isByte
      (Trace.Monitor.view kvPort .server [e]))) = reads [e] := by
  simp only [Trace.Monitor.view, Trace.Monitor.dataOf, Trace.along, reads, List.filterMap_cons,
    List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, readOf, kvPort]
  by_cases hr : e.call.name = readName
  · simp only [hr, ↓reduceIte]
    by_cases hlt : e.answer.result % 2 ^ 64 < 256
    · simp [hlt, Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]
    · by_cases heq : e.answer.result % 2 ^ 64 = 256 <;>
        simp [hlt, heq, Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]
  · simp only [hr, ↓reduceIte]
    by_cases hp : e.call.name = putName
    · simp only [hp, ↓reduceIte]
      by_cases hlen : e.call.args.length = 1 <;>
        simp [hlen, Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]
    · simp only [hp, ↓reduceIte]
      by_cases hx : e.call.name = .syscall 60 <;>
        simp [hx, Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]

theorem chunkBytes_toServer_server (t : List Event) :
    chunkBytes (Trace.along .toServer (Trace.Monitor.dataOf Trace.Chunk.isByte
      (Trace.Monitor.view kvPort .server t))) = reads t := by
  induction t with
  | nil => rfl
  | cons e rest ih =>
    have he : e :: rest = [e] ++ rest := rfl
    rw [he, view_append, dataOf_append, along_append, chunkBytes_append, reads_append, ih,
      chunkBytes_single_toServer_server]

private theorem chunkBytes_single_toServer_client (e : Event) :
    chunkBytes (Trace.along .toServer (Trace.Monitor.dataOf Trace.Chunk.isByte
      (Trace.Monitor.view kvPort .client [e]))) = writes [e] := by
  simp only [Trace.Monitor.view, Trace.Monitor.dataOf, Trace.along, writes, List.filterMap_cons,
    List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, wroteOf, kvPort]
  by_cases hr : e.call.name = readName
  · simp only [hr, ↓reduceIte]
    by_cases hlt : e.answer.result % 2 ^ 64 < 256
    · simp [hlt, Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]
    · by_cases heq : e.answer.result % 2 ^ 64 = 256 <;>
        simp [hlt, heq, Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]
  · simp only [hr, ↓reduceIte]
    by_cases hp : e.call.name = putName
    · simp only [hp, ↓reduceIte]
      cases hargs : e.call.args with
      | nil => simp [chunkBytes]
      | cons b bs =>
        cases bs with
        | nil => simp [Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]
        | cons _ _ => simp [chunkBytes]
    · simp only [hp, ↓reduceIte]
      by_cases hx : e.call.name = .syscall 60 <;>
        simp [hx, Trace.Role.msg, Trace.Chunk.isByte, chunkBytes]

theorem chunkBytes_toServer_client (t : List Event) :
    chunkBytes (Trace.along .toServer (Trace.Monitor.dataOf Trace.Chunk.isByte
      (Trace.Monitor.view kvPort .client t))) = writes t := by
  induction t with
  | nil => rfl
  | cons e rest ih =>
    have he : e :: rest = [e] ++ rest := rfl
    rw [he, view_append, dataOf_append, along_append, chunkBytes_append, writes_append, ih,
      chunkBytes_single_toServer_client]

theorem chunkBytes_prefix {a b : List (Trace.Msg Trace.Chunk)} (h : a <+: b) :
    chunkBytes a <+: chunkBytes b := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨chunkBytes r, by simp⟩

theorem chunkBytes_eq_of_bytes {dir : Trace.Dir} {a b : List (Trace.Msg Trace.Chunk)}
    (ha : ∀ m ∈ a, m.dir = dir ∧ Trace.Chunk.isByte m.payload = true)
    (hb : ∀ m ∈ b, m.dir = dir ∧ Trace.Chunk.isByte m.payload = true)
    (heq : chunkBytes a = chunkBytes b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons m rest =>
      obtain ⟨_, hm⟩ := hb m (by simp)
      cases hp : m.payload <;> simp [hp, Trace.Chunk.isByte] at hm
      simp [chunkBytes, hp] at heq
  | cons x xs ih =>
    cases b with
    | nil =>
      obtain ⟨_, hx⟩ := ha x (by simp)
      cases hp : x.payload <;> simp [hp, Trace.Chunk.isByte] at hx
      simp [chunkBytes, hp] at heq
    | cons y ys =>
      obtain ⟨dx, hx⟩ := ha x (by simp)
      obtain ⟨dy, hy⟩ := hb y (by simp)
      cases px : x.payload <;> simp [px, Trace.Chunk.isByte] at hx
      cases py : y.payload <;> simp [py, Trace.Chunk.isByte] at hy
      simp only [chunkBytes, List.flatMap_cons, px, py, List.cons_append, List.nil_append,
        List.cons.injEq] at heq
      obtain ⟨hv, hrest⟩ := heq
      have hxy : x = y := by
        cases x; cases y; simp_all
      subst hxy
      congr 1
      exact ih (fun m hm => ha m (by simp [hm])) (fun m hm => hb m (by simp [hm])) hrest

theorem split_feed_input (fs : List Frame) (inp : Input) (bs : List Nat) :
    (bs.foldl Split.feed ⟨fs, inp⟩).input = (bs.foldl Split.feed ⟨[], inp⟩).input := by
  induction bs generalizing fs inp with
  | nil => rfl
  | cons x xs ixs =>
    simp only [List.foldl_cons, Split.feed]
    cases inp.feed x <;> simp [ixs]

theorem wire_step_input {c0 c1 : Conn} {e : Event} (h : Conn.step c0 e = some c1) :
    c1.input = ((readOf e).foldl Split.feed ⟨[], c0.input⟩).input := by
  unfold readOf
  by_cases hr : e.call.name = readName
  · simp only [hr]
    by_cases hlt : e.answer.result % 2 ^ 64 < 256
    · simp only [hlt]
      unfold Conn.step Conn.read at h
      simp only [hr, ↓reduceIte, hlt, show e.answer.result % 2 ^ 64 ≠ 256 by omega] at h
      by_cases hcl : c0.closed = true ∨ c0.owed ≠ []
      · simp [hcl] at h
      · simp only [hcl, ↓reduceIte] at h
        cases hf : c0.input.feed (e.answer.result % 2 ^ 64) with
        | more inp => simp [hf] at h; subst h; simp [Split.feed, hf]
        | frame len kept => simp [hf] at h; subst h; simp [Split.feed, hf]
    · simp only [hlt]
      unfold Conn.step Conn.read at h
      simp only [hr, ↓reduceIte, hlt] at h
      by_cases heq : e.answer.result % 2 ^ 64 = 256
      · simp only [heq, ↓reduceIte] at h
        by_cases hco : c0.closed = true ∨ c0.owed ≠ []
        · simp [hco] at h
        · simp [hco] at h; subst h; rfl
      · simp [heq, ite_self] at h
  · simp only [hr, false_and, ↓reduceIte, List.foldl_nil]
    simp only [Conn.step, hr, ↓reduceIte] at h
    by_cases hp : e.call.name = putName
    · simp only [hp, ↓reduceIte, Conn.write] at h
      cases hc : c0.closed <;> cases ho : c0.owed <;>
        rcases hargs : e.call.args with _ | ⟨_, _ | _⟩ <;> simp [hc, ho, hargs] at h
      cases h.2; rfl
    · simp only [hp, ↓reduceIte] at h
      by_cases he : e.call.name = .syscall 60
      · simp only [he, ↓reduceIte, Conn.exit] at h
        cases hc : c0.closed <;> cases ho : c0.owed <;> simp [hc, ho] at h
        · cases h.2; rfl
        · subst h; rfl
        · subst h; rfl
      · simp [he] at h

theorem wire_run_input {n : Nat} {c0 c1 : Conn} {events : List Event}
    (h : (wire n).run c0 events = some c1) :
    c1.input = ((reads events).foldl Split.feed ⟨[], c0.input⟩).input := by
  induction events generalizing c0 with
  | nil => cases h; rfl
  | cons e rest ih =>
    rw [Trace.Monitor.run_cons] at h
    cases hs : Conn.step c0 e with
    | none => simp [wire, hs] at h
    | some mid =>
      simp only [wire, hs, Option.bind_some] at h
      rw [reads, List.flatMap_cons, List.foldl_append, split_feed_input, ← wire_step_input hs]
      exact ih h

theorem kvGlobal_step_closed (m : Trace.Msg Trace.Chunk) (next : Phase)
    (h : kvGlobal.step .closed m = some next) :
    next = .closed ∧ m ≠ ⟨.toServer, .eof⟩ ∧
      ¬(m.dir = .toServer ∧ Trace.Chunk.isByte m.payload = true) := by
  rcases m with ⟨_ | _, _ | _ | _⟩ <;>
    dsimp [kvGlobal, Phase.read, Phase.write, Phase.exits, Trace.Chunk.isByte] at h ⊢
  · split at h <;> cases h
  · cases h
  · exact ⟨(Option.some.inj h).symm, by decide, by decide⟩
  · cases h
  · exact ⟨(Option.some.inj h).symm, by decide, by decide⟩
  · exact ⟨(Option.some.inj h).symm, by decide, by decide⟩

theorem kvGlobal_closed_no_read {rest : List (Trace.Msg Trace.Chunk)} {f : Phase}
    (hrun : kvGlobal.run .closed rest = some f) :
    (⟨.toServer, .eof⟩ ∉ rest) ∧
    Trace.along .toServer (Trace.Monitor.dataOf Trace.Chunk.isByte rest) = [] := by
  induction rest with
  | nil => simp [Trace.Monitor.dataOf, Trace.along]
  | cons m ms ih =>
    rw [Trace.Monitor.run_cons] at hrun
    cases hstep : kvGlobal.step .closed m with
    | none => simp [hstep] at hrun
    | some next =>
      simp only [hstep, Option.bind_some] at hrun
      obtain ⟨rfl, hm1, hm2⟩ := kvGlobal_step_closed m next hstep
      obtain ⟨heof, hdata⟩ := ih hrun
      refine ⟨fun hmem => ?_, ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hms
        · exact hm1 rfl
        · exact heof hms
      · rw [Trace.Monitor.dataOf_cons]
        cases hby : Trace.Chunk.isByte m.payload
        · exact hdata
        · have hd : m.dir ≠ .toServer := fun hd => hm2 ⟨hd, hby⟩
          cases hmd : m.dir
          · exact absurd hmd hd
          · have hd' : ¬(m.dir == Trace.Dir.toServer) = true := by simp [hmd]
            simp only [Trace.along, List.filter_cons, hd', Bool.false_eq_true, ↓reduceIte]
            exact hdata

theorem kvGlobal_run_from_closed :
    ∀ {xs : List (Trace.Msg Trace.Chunk)} {out : Phase},
      kvGlobal.run .closed xs = some out → out = .closed
  | [], _, hr => by cases hr; rfl
  | x :: xs, out, hr => by
    rw [Trace.Monitor.run_cons] at hr
    cases hx : kvGlobal.step .closed x with
    | none => simp [hx] at hr
    | some n =>
      simp only [hx, Option.bind_some] at hr
      obtain ⟨rfl, -, -⟩ := kvGlobal_step_closed x n hx
      exact kvGlobal_run_from_closed hr

theorem kvGlobal_run_closed_of_close :
    ∀ {st : Phase} {p : List (Trace.Msg Trace.Chunk)} {s : Phase},
      kvGlobal.run st p = some s → ⟨.toClient, .close⟩ ∈ p → s = .closed
  | _, [], _, _, hcl => by cases hcl
  | st, m :: ms, s, hrun, hcl => by
    rw [Trace.Monitor.run_cons] at hrun
    cases hstep : kvGlobal.step st m with
    | none => simp [hstep] at hrun
    | some next =>
      simp only [hstep, Option.bind_some] at hrun
      rcases List.mem_cons.mp hcl with rfl | hms
      · have hnc : next = .closed := by
          simp only [kvGlobal] at hstep
          split at hstep <;> cases hstep; rfl
        subst hnc
        exact kvGlobal_run_from_closed hrun
      · exact kvGlobal_run_closed_of_close hrun hms

end Millipede.Examples.Kv.Spec

namespace Millipede.Examples.Kv

open Millipede.Lib

private theorem natBytes_1 (b : UInt8) : Memory.natBytes b.toNat 1 = [b] := by
  have := b.toNat_lt
  rw [show (1 : Nat) = 0 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt this,
    UInt8.ofNat_toNat]
  rfl

open Std.WP in
/-- Calling `exit 0` appends one syscall-60 event to the world. -/
public theorem exit_triple (ctx : Core.Ctx) (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall 60) exit.sig [Data.toVal status] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (status = 0)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = .syscall 60)
      Lean.Order.bot := by
  apply Triple.intro
  rintro rfl
  have hbase := @Effect.extern_triple UInt64 ctx (.syscall 60) exit.sig
    [Data.toVal (0 : UInt64)] w (fun x : UInt64 => (Data.toVal x, []))
    (.syscall 60) (fun _ _ => rfl)
  have h0 : Memory.natBytes 0 8 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hpre : ∃ r, ctx.callExtern (.syscall 60) exit.sig [Data.toVal (0 : UInt64)] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        exit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, UInt64.toNat_zero, h0,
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

open Std.WP in
/-- Calling `putByte b` appends one `putName` event with argument `[b.toNat]`. -/
public theorem putByte_triple (ctx : Core.Ctx) (b : UInt8) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.externC "mp_putbyte") putByte.sig [Data.toVal b] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      True
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = putName ∧ e.call.args = [b.toNat])
      Lean.Order.bot := by
  apply Triple.intro
  intro _
  have hbase := @Effect.extern_triple UInt64 ctx (.externC "mp_putbyte") putByte.sig
    [Data.toVal b] w (fun x : UInt64 => (Data.toVal x, []))
    putName (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern putName putByte.sig [Data.toVal b] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        putByte.sig, putName, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u8, natBytes_1,
        Millipede.toNat_lt_u8, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        putByte.sig, putName, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u8, natBytes_1,
        Millipede.toNat_lt_u8, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, rfl, ?_⟩
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [putByte.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u8, natBytes_1, Millipede.toNat_lt_u8] at hparams
    subst hparams
    simp [Core.Layout.bytesToNat]
  · simp (disch := first | omega | decide) [putByte.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u8, natBytes_1, Millipede.toNat_lt_u8] at hparams
    subst hparams
    simp [Core.Layout.bytesToNat]

open Std.WP in
/-- Calling `readByte 0` appends one `readName` event whose result matches the answer and respects
`readByte.Assumption`. -/
public theorem readByte_triple (ctx : Core.Ctx) (fd : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.externC "mp_readbyte") readByte.sig [Data.toVal fd] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (fd = 0)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = readName ∧
        v.1.toNat = e.answer.result % 2 ^ 64 ∧ (readByte.Assumption e → v.1.toNat ≤ 256))
      Lean.Order.bot := by
  apply Triple.intro
  rintro rfl
  have hbase := @Effect.extern_triple UInt64 ctx (.externC "mp_readbyte") readByte.sig
    [Data.toVal (0 : UInt64)] w (fun x : UInt64 => (Data.toVal x, []))
    readName (fun _ _ => rfl)
  have h0 : Memory.natBytes 0 8 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hpre : ∃ r, ctx.callExtern readName readByte.sig [Data.toVal (0 : UInt64)] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        readByte.sig, readName, Core.externParams,
        Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, UInt64.toNat_zero, h0,
        Core.Layout.bytesToNat, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        readByte.sig, readName, Core.externParams,
        Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, hres, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨_, _, _, _, hworld, hres_ans⟩ := Effect.callExtern_answered hr
  have hrf : Data.toVal v.1 = r.result := congrArg Prod.fst hres
  rw [← hrf] at hres_ans
  refine ⟨_, hw.trans hworld, rfl, ?_,
    fun ha => readByte_assumption_le ⟨hr, hres, hw⟩ (hw.trans hworld) ha⟩
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp [readByte.sig, Core.externResult_scalar, Core.Scalar.size, Data.toVal_u64] at hres_ans
    exact hres_ans.symm
  · simp [readByte.sig, Core.externResult_scalar, Core.Scalar.size, Data.toVal_u64] at hres_ans
    exact hres_ans.symm

/-- A `putByte` event never projects to a server close message. -/
public theorem close_not_mem_view_put {e : Event} (hn : e.call.name = putName)
    {b : Nat} (ha : e.call.args = [b]) :
    ⟨.toClient, .close⟩ ∉ Trace.Monitor.view kvPort .server [e] := by
  simp [Trace.Monitor.view, kvPort, Trace.Role.msg, hn, ha]

/-- A sub-256 `readByte` event never projects to a server close message. -/
public theorem close_not_mem_view_read {e : Event} (hn : e.call.name = readName)
    (hlt : e.answer.result % 2 ^ 64 < 256) :
    ⟨.toClient, .close⟩ ∉ Trace.Monitor.view kvPort .server [e] := by
  simp [Trace.Monitor.view, kvPort, Trace.Role.msg, hn, hlt]

/-- A trace ends cleanly for `kv`: the server exits only after end-of-input or a quit frame. -/
public def ServerEnds (t : List Event) : Prop :=
  protocol.Accepts t ∧
  (⟨.toClient, .close⟩ ∈ Trace.Monitor.view kvPort .server t →
    ⟨.toServer, .eof⟩ ∈ Trace.Monitor.view kvPort .server t ∨
    Spec.hasQuitFrame (Spec.reads t) = true)

/-- `ServerEnds` is closed under prefixes. -/
public theorem serverEnds_prefixClosed : Trace.PrefixClosed ServerEnds := by
  intro t p hp ⟨hacc, hcl⟩
  refine ⟨protocol.accepts_prefixClosed t p hp hacc, fun hmem => ?_⟩
  obtain ⟨r, rfl⟩ := hp
  have hmem' : ⟨.toClient, .close⟩ ∈ Trace.Monitor.view kvPort .server (p ++ r) := by
    rw [Spec.view_append]
    exact List.mem_append_left _ hmem
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Trace.Monitor.run_view hacc)
  rw [Spec.view_append, Trace.Monitor.run_append] at hs
  cases hp_run : kvGlobal.run kvGlobal.start (Trace.Monitor.view kvPort .server p) with
  | none => simp [hp_run] at hs
  | some mid =>
    simp only [hp_run, Option.bind_some] at hs
    have hmid : mid = .closed := Spec.kvGlobal_run_closed_of_close hp_run hmem
    subst hmid
    obtain ⟨heof_r, hdata_r⟩ := Spec.kvGlobal_closed_no_read hs
    have hreads_r : Spec.reads r = [] := by
      rw [← Spec.chunkBytes_toServer_server, hdata_r]
      rfl
    rcases hcl hmem' with heof | hquit
    · simp only [Spec.view_append, List.mem_append] at heof
      rcases heof with heof_p | heof_r'
      · exact .inl heof_p
      · exact absurd heof_r' heof_r
    · right
      simpa [Spec.reads_append, hreads_r] using hquit

end Millipede.Examples.Kv
