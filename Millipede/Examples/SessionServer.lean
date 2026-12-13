module

public import Millipede.Examples.Sessions

/-!
# A request handler over the table of sessions

`handle` serves one request of a server against its table of sessions, which `Sessions` defines in
another module. It opens, updates or closes a session, or moves one to a new key, by calling the
table's atomic operations, and it is atomic itself: it returns `err` only before its first write
or straight from a failed atomic call, which `mp def` checks with the declarations of the callees
alone.

So `handle`'s `ensures` clause speaks only of requests that succeed, and `handle_keeps` shows that
every request keeps the table's invariant: the successful path from the clause and the failing
one from atomicity, since a failed request leaves the table as it was.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.SessionServer

open Millipede.Examples

/-- A request: its operation, the session's key, the new key of a move and a value. This is data. -/
public structure Request where
  /-- 0 opens a session, 1 updates it, 2 closes it and 3 moves it to `key2` -/
  op : UInt64
  /-- the key of the session -/
  key : UInt64
  /-- the session's new key, for a move -/
  key2 : UInt64
  /-- the session's value, for an open or an update -/
  val : UInt64
  deriving Data

-- serve one request, giving the session's value on a move and 0 otherwise; a move reads the old
-- session, opens the new one and only then frees the old key, by `evict`, which cannot fail
mp def atomic handle (t : &mut Sessions.Table) (req : &Request)
    ensures ∀ v, result = ok v → t.Inv → t'.Inv : Result Unit UInt64 := do
  if req.op == 0 then
    match Sessions.insert (&mut t) req.key req.val with
    | err e => return err e
    | ok _ => return ok 0
  if req.op == 1 then
    match Sessions.update (&mut t) req.key req.val with
    | err e => return err e
    | ok _ => return ok 0
  if req.op == 2 then
    match Sessions.remove (&mut t) req.key with
    | err e => return err e
    | ok _ => return ok 0
  if req.op == 3 then
    match Sessions.lookup &t req.key with
    | err e => return err e
    | ok v =>
      match Sessions.insert (&mut t) req.key2 v with
      | err e => return err e
      | ok _ =>
        Sessions.evict (&mut t) req.key
        return ok v
  return err ()

/-- A request that `handle` serves keeps the table's invariant, whether it succeeds or fails. The
proof reads `handle`'s postcondition: its `ensures` clause covers the requests that succeed, and
the clause of atomicity says that one that fails leaves the table as it was. -/
public theorem handle_keeps {t t' : Sessions.Table} {req : Request} {r : Result Unit UInt64}
    (h : handle t req = some (r, t')) (hinv : t.Inv) : t'.Inv := by
  have hpost := Triple.post_of_eq_some (r, t') (handle.spec t req) (handle.pre_of_isSome t req) h
  exact Atomic.keeps (inv := Sessions.Table.Inv) hpost.2 hpost.1 hinv

end Millipede.Examples.SessionServer

mp unit
