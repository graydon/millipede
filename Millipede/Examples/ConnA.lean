module

public import Millipede.Meta
public import Millipede.Lib.Mono

/-!
# A connection table: one connection

A connection of a small server moves along a state diagram shaped like TCP's: an idle slot accepts
a connection, which an acknowledgement establishes, and which a reset, an abort or the end of a
close ends in `closed`, from which nothing leads. The state is a guarded field, so each assignment
to it carries the obligation that the diagram allows the move, which `mp def` decides in the arm of
the `match` that fixes the state before it, and each function lent a connection publishes in
`f.keeps` that its state only moved along the diagram.

`drain` charges the bytes of a segment to a work budget, one unit each, so its declaration says
that it only spent the budget, and `credit` counts them on an open connection. `handle` applies a
segment to a connection. `Millipede.Examples.ConnB` keeps a table of these connections in a
server's root, through their declarations alone.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Examples.Conn

open Millipede

/-- The state of a connection. This is data, an enum without payloads. -/
inductive ConnState where
  /-- a slot that has held no connection -/
  | idle
  /-- a connection whose opening segment is answered, waiting for its acknowledgement -/
  | synRcvd
  /-- an open connection -/
  | established
  /-- a connection that its peer has begun to close -/
  | finWait
  /-- a connection that has ended, for good -/
  | closed
  deriving Data

/-- The moves of a connection's state. -/
inductive ConnState.Step : ConnState → ConnState → Prop where
  /-- an idle slot accepts a connection -/
  | accept : Step .idle .synRcvd
  /-- the peer acknowledges the answer -/
  | ack : Step .synRcvd .established
  /-- the peer resets a connection that is opening -/
  | reset : Step .synRcvd .closed
  /-- the peer begins to close an open connection -/
  | fin : Step .established .finWait
  /-- an open connection is aborted -/
  | abort : Step .established .closed
  /-- the close completes -/
  | done : Step .finWait .closed

mp guard ConnState step ConnState.Step

/-- A closed connection never moves again. -/
theorem ConnState.closed_stays {s : ConnState}
    (h : Guard.Reach ConnState.Step .closed s) : s = .closed :=
  Guard.Reach.terminal (fun _ step => nomatch step) h

/-- A connection of the table. This is data. -/
structure Conn where
  /-- the identifier the server gave the connection when it accepted it -/
  id : UInt64
  /-- where the connection is in its state diagram -/
  state : ConnState
  /-- the bytes received on the connection, a statistic that wraps -/
  bytes : UInt64
  deriving Data

mp guard Conn

-- accept a connection with identifier `id` into an idle slot, and say whether the slot was idle
mp def accept (c : &mut Conn) (id : UInt64) : Bool := do
  match c.state with
  | .idle =>
    c.id := id
    c.state := .synRcvd
    return true
  | _ => return false

-- the peer's acknowledgement establishes an opening connection
mp def acknowledge (c : &mut Conn) : Unit := do
  match c.state with
  | .synRcvd => c.state := .established
  | _ => return

-- the peer's reset closes an opening or open connection
mp def reset (c : &mut Conn) : Unit := do
  match c.state with
  | .synRcvd => c.state := .closed
  | .established => c.state := .closed
  | _ => return

-- the peer's close moves an open connection to `finWait`, and a second one closes it
mp def finish (c : &mut Conn) : Unit := do
  match c.state with
  | .established => c.state := .finWait
  | .finWait => c.state := .closed
  | _ => return

-- spend up to `n` units of the budget, at most 1024, one at a time, as far as it lasts, and give
-- the number spent
mp def drain (b : &mut Budget) (n : UInt64) : UInt64 := do
  let mut got : UInt64 := 0
  for _ in 0...<1024 do
    if got == n then break
    if b.left == 0 then break
    Budget.spend (&mut b) 1
    got := got +% 1
  got

-- count `n` bytes received on an open connection
mp def credit (c : &mut Conn) (n : UInt64) : Unit := do
  match c.state with
  | .established => c.bytes := c.bytes +% n
  | _ => return

/-- A segment received for a connection. This is data. -/
structure Segment where
  /-- what the segment does: 1 opens, 2 acknowledges, 3 resets, 4 closes, 5 carries data, and
  anything else is no segment -/
  kind : UInt8
  /-- the slot of the connection it is for -/
  slot : UInt64
  /-- the bytes of data it carries -/
  len : UInt64
  deriving Data

-- apply the segment `seg` to the connection `c`, of which `got` bytes of data were paid for, and
-- say whether it accepted a connection with identifier `id`
mp def handle (c : &mut Conn) (seg : Segment) (id : UInt64) (got : UInt64) : Bool := do
  let mut took := false
  if seg.kind == 1 then
    took := accept (&mut c) id
  else if seg.kind == 2 then
    acknowledge (&mut c)
  else if seg.kind == 3 then
    reset (&mut c)
  else if seg.kind == 4 then
    finish (&mut c)
  else if seg.kind == 5 then
    credit (&mut c) got
  took

end Millipede.Examples.Conn
