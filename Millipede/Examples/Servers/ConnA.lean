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

The server reaches the world through two C functions: `send` answers a peer with a control
segment and gives 0 when it went out, and `recvSeg` reads the next segment. `accept` answers an
opening segment before it takes the slot, and it is marked `atomic`: it returns `err` when the
slot is not idle or the answer did not go out, and then leaves the connection as it was, though the
world holds the failed send. `handle` applies a segment to a connection, so it calls the world too,
and its `keeps` is proved through the relation that `accept`'s postcondition carries.

`drain` charges the bytes of a segment to a work budget, one unit each, so its declaration says
that it only spent the budget, and `credit` counts them on an open connection.
`Millipede.Examples.Servers.ConnB` keeps a table of these connections in a server's root, through their
declarations alone.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Conn

open Millipede

/-- The state of a connection. This is data, an enum without payloads. -/
public inductive ConnState where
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
public inductive ConnState.Step : ConnState → ConnState → Prop where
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

-- answer the peer of connection `id` with a control segment of kind `kind`, giving 0 when it went
-- out
mp extern c "mp_send" send (kind : UInt64) (id : UInt64) stack 32 cost 64 : UInt64
-- read the next segment from `fd`, packed in a word: its kind in the low byte, where 1 opens, 2
-- acknowledges, 3 resets, 4 closes and 5 carries data, the slot of its connection in the next byte,
-- and the bytes of data it carries above them
mp extern c "mp_recvseg" recvSeg (fd : UInt64) stack 32 cost 64 : UInt64

/-- A closed connection never moves again. -/
public theorem ConnState.closed_stays {s : ConnState}
    (h : Guard.Reach ConnState.Step .closed s) : s = .closed :=
  Guard.Reach.terminal (fun _ step => nomatch step) h

/-- A connection of the table. This is data. -/
public structure Conn where
  /-- the identifier the server gave the connection when it accepted it -/
  id : UInt64
  /-- where the connection is in its state diagram -/
  state : ConnState
  /-- the bytes received on the connection, a statistic that wraps -/
  bytes : UInt64
  deriving Data

mp guard Conn

-- accept a connection with identifier `id` into an idle slot once its answer has gone out;
-- otherwise leave the slot as it was
mp def atomic accept (c : &mut Conn) (id : UInt64) : Result Unit Unit := do
  match c.state with
  | .idle =>
    let sent := send 1 id
    if sent != 0 then return err ()
    c.id := id
    c.state := .synRcvd
    return ok ()
  | _ => return err ()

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
public mp def drain (b : &mut Budget) (n : UInt64) : UInt64 := do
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

-- apply a segment of kind `kind` to the connection `c`, of which `got` bytes of data were paid
-- for, and say whether it accepted a connection with identifier `id`; an opening segment is
-- answered through the world
public mp def handle (c : &mut Conn) (kind : UInt64) (id : UInt64) (got : UInt64) : Bool := do
  let mut took := false
  if kind == 1 then
    match accept (&mut c) id with
    | ok _ => took := true
    | err _ => took := false
  else if kind == 2 then
    acknowledge (&mut c)
  else if kind == 3 then
    reset (&mut c)
  else if kind == 4 then
    finish (&mut c)
  else if kind == 5 then
    credit (&mut c) got
  took

end Millipede.Examples.Conn

mp unit
