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

end Millipede.Examples.Kv.Spec
