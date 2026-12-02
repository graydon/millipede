module

@[expose] public section

/-!
# Extern events, oracles and the world

An extern call is observed as an `Event`, which records the symbol, the integer arguments, the
contents of the buffers the callee reads, the result word, and the contents of the buffers it
writes. Buffer addresses never appear, because an extern's answer depends only on contents. A C
function that returns two words gets its second word from the oracle's reply as well, and the
event does not record that word.

An `Oracle` answers every call, given the history of events so far. Both the source semantics and
the machine semantics are functions of the oracle, and the observable behaviour of a program is
its event trace. A theorem that holds for every oracle treats the oracle as an adversary.

`World` is the state that the semantics threads, which is the events so far and whether the
program has exited. After `exit` the trace is frozen, so later calls record nothing and return
`0`. This module is independent of the object language, so the machine side can import it alone.

## Theorem map

`World.call` performs a call for the source semantics and `World.ask` for the machine, which
needs the raw reply. `World.ask_snd` says that both produce the same world, `World.ask_fst_nil`
and `World.call_fst` relate the word delivered to the raw reply, and `World.call_prefix` and
`World.call_halted` say that a call only appends to the trace and does nothing once halted.

The world is described in doc/design/world.md.
-/

namespace Millipede

/-- A call as the caller presents it. This is data, the inputs of one extern call. -/
structure Call where
  /-- the extern's symbol -/
  sym : String
  /-- the word arguments in parameter order, without the buffers -/
  args : List UInt64
  /-- the bytes of each input buffer, in parameter order -/
  bytesIn : List (List UInt8)
  /-- the capacity of each output buffer, in parameter order -/
  outCaps : List Nat := []
deriving DecidableEq, Repr

/-- The oracle's answer to a call. This is data. -/
structure Reply where
  /-- the result word -/
  result : UInt64
  /-- the bytes written into each output buffer, truncated to the buffer's capacity when
  recorded -/
  bytesOut : List (List UInt8) := []
  /-- the second result word, which a C function returning two words leaves in `rdx`; it is `0`
  for every other call -/
  result2 : UInt64 := 0
deriving DecidableEq, Repr

/-- One observed extern call, as the trace records it. This is data. -/
structure Event where
  /-- the extern's symbol -/
  sym : String
  /-- the word arguments in parameter order -/
  args : List UInt64
  /-- the bytes of each input buffer -/
  bytesIn : List (List UInt8)
  /-- the result word -/
  result : UInt64
  /-- the bytes written into each output buffer, at most its capacity -/
  bytesOut : List (List UInt8)
deriving DecidableEq, Repr

/-- An oracle answers each call given the history, which is all earlier events, oldest first. The
position of a call in the trace is `history.length`. This is data, a function the semantics
consults. -/
structure Oracle where
  /-- the reply to a call after a history -/
  answer : List Event → Call → Reply

/-- The bytes actually written, which for each output buffer of capacity `cap` are the first `cap`
bytes the oracle offered, or none if it offered none. It is structural on the capacity list. -/
def fitOut : List Nat → List (List UInt8) → List (List UInt8)
  | [], _ => []
  | _ :: caps, [] => [] :: fitOut caps []
  | cap :: caps, bs :: bss => bs.take cap :: fitOut caps bss

/-- One output buffer of capacity `c` receives at most `c` bytes. -/
theorem fitOut_one_le (c : Nat) (bss : List (List UInt8)) : ((fitOut [c] bss).headD []).length ≤ c := by
  cases bss <;> simp [fitOut] <;> omega

/-- The event recorded for call `c` answered by `r`. -/
def Call.event (c : Call) (r : Reply) : Event :=
  { sym := c.sym, args := c.args, bytesIn := c.bytesIn, result := r.result,
    bytesOut := fitOut c.outCaps r.bytesOut }

/-- The state that the semantics threads. This is data. -/
structure World where
  /-- the events so far, oldest first -/
  events : List Event
  /-- whether `exit` has been called -/
  halted : Bool
deriving DecidableEq, Repr

/-- The world before the program starts. -/
def World.init : World := ⟨[], false⟩

/-- The word a call delivers to the program. A call with exactly one output buffer, of capacity
`1` as in `read(fd, buf, 1)`, delivers the byte read when the result is `1`, and `2^64 - 1`
otherwise, for end of input or an error, which is the convention of `getc`. The byte is the one
the oracle offered, or `0` if it offered none, since the compiled code clears the buffer first.
Every other call delivers the result word. -/
def Call.value (c : Call) (r : Reply) : UInt64 :=
  if c.outCaps = [1] then
    if r.result = 1 then (((fitOut [1] r.bytesOut).headD []).headD 0).toUInt64
    else UInt64.ofNat (2 ^ 64 - 1)
  else r.result

/-- Perform an extern call under the oracle `oracle`. If the program has already exited, nothing is
recorded and the result is `0`. A `noreturn` extern such as `exit` records its event with result
`0` without consulting the oracle, and halts the world. Otherwise the oracle answers given the
history, the event is appended, and the program gets the call's value `Call.value`. -/
def World.call (oracle : Oracle) (c : Call) (noreturn : Bool) (w : World) : UInt64 × World :=
  if w.halted then (0, w)
  else if noreturn then (0, ⟨w.events ++ [c.event ⟨0, [], 0⟩], true⟩)
  else
    let r := oracle.answer w.events c
    (c.value r, ⟨w.events ++ [c.event r], false⟩)

/-- The raw answer to a call as the machine sees it, with the result word in a register and the
bytes written into the output buffers. It is the oracle's reply, or `⟨0, [], 0⟩` once halted or for
a `noreturn` call, together with the world that `World.call` produces. -/
def World.ask (oracle : Oracle) (c : Call) (noreturn : Bool) (w : World) : Reply × World :=
  if w.halted then (⟨0, [], 0⟩, w)
  else if noreturn then (⟨0, [], 0⟩, ⟨w.events ++ [c.event ⟨0, [], 0⟩], true⟩)
  else
    let r := oracle.answer w.events c
    (r, ⟨w.events ++ [c.event r], false⟩)

/-- `World.ask` and `World.call` produce the same world. -/
@[simp] theorem World.ask_snd (oracle : Oracle) (c : Call) (nr : Bool) (w : World) :
    (w.ask oracle c nr).2 = (w.call oracle c nr).2 := by
  unfold World.ask World.call; split <;> (try split) <;> rfl

/-- For a call without output buffers, `World.call` delivers the raw result word. -/
theorem World.ask_fst_nil (oracle : Oracle) (sym : String) (args : List UInt64)
    (bs : List (List UInt8)) (nr : Bool) (w : World) :
    (w.ask oracle ⟨sym, args, bs, []⟩ nr).1.result = (w.call oracle ⟨sym, args, bs, []⟩ nr).1 := by
  unfold World.ask World.call; split <;> (try split) <;> rfl

/-- A call that is answered delivers the value of the raw answer. -/
theorem World.call_fst (oracle : Oracle) (c : Call) (w : World) (hh : w.halted = false) :
    (w.call oracle c false).1 = c.value (w.ask oracle c false).1 := by
  simp [World.call, World.ask, hh]

/-- Calls only ever append to the trace. -/
theorem World.call_prefix (oracle : Oracle) (c : Call) (nr : Bool) (w : World) :
    w.events <+: (w.call oracle c nr).2.events := by
  unfold World.call
  split
  · exact List.prefix_refl _
  · split <;> exact List.prefix_append _ _

/-- Once halted, a call changes nothing and returns `0`. -/
@[simp] theorem World.call_halted (oracle : Oracle) (c : Call) (nr : Bool) (w : World)
    (h : w.halted = true) : w.call oracle c nr = (0, w) := by
  simp [World.call, h]

end Millipede
