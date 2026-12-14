module

public import Millipede.Meta

/-!
# Failure atomicity

Each function here is marked `atomic`, and `mp def` proves its theorem `f.atomic` and its
specification, which the `#check`s confirm. `scan` validates in a loop and commits in a loop that
returns, `fill` validates in a loop that carries a local and commits in a loop that writes on
every iteration, `swap` carries two exclusive parameters through one loop, `count` carries a
parameter and a local, and `twice`, `bound` and `relay` call an atomic function and `match` on
its result, bind it first, or return it as it is.

`setAt` is generic over the length of its array, and its clause binds the length first; `setLate`
is its refusal.

The refusals name the write and the return of `err` after it: a write before a validation, the
`ok` path of an atomic call before an `err`, the call of a function that is not atomic, and a write
in a loop whose next iteration may return `err`. A function without a `Result`, without an
exclusive parameter, or with an exclusive slice is refused too.

The suite catches a seeded bug: when the check took a loop's head to be the point before the
loop, without the writes of the iterations before, `late` was accepted, its `#guard_msgs` failed,
and `late.atomic` was left unproved.
-/

set_option experimental.vcgen true

namespace Millipede.TestAtomic

/-- A small table. This is data. -/
public structure Cells where
  /-- the values -/
  vals : Arr UInt64 8
  /-- whether each value is set -/
  set : Arr Bool 8
  deriving Data

mp def atomic scan (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  for i in 0...<8 do
    if c.set[i] && c.vals[i] == v then return err ()
  for i in 0...<8 do
    if !c.set[i] then
      c.set[i] := true
      c.vals[i] := v
      return ok ()
  return err ()

mp def atomic fill (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  let mut seen : UInt64 := 0
  for i in 0...<8 do
    if c.set[i] then seen := seen +% 1
    if c.vals[i] == v then return err ()
  if seen == 0 then return err ()
  for i in 0...<8 do
    c.vals[i] := v
  return ok ()

mp def atomic swap (a : &mut Cells) (b : &mut Cells) (k : UInt64) : Result Unit Unit := do
  if k == 0 then return err ()
  for i in 0...<8 do
    let x := a.vals[i]
    a.vals[i] := b.vals[i]
    b.vals[i] := x
  return ok ()

mp def atomic count (c : &mut Cells) (n : &mut UInt64) : Result Unit Unit := do
  if c.set[0] then return err ()
  let mut cleared : UInt64 := 0
  for i in 0...<8 do
    if c.set[i] then
      c.set[i] := false
      cleared := cleared +% 1
  n := cleared
  return ok ()

mp def atomic put (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  if c.set[0] then return err ()
  c.set[0] := true
  c.vals[0] := v
  return ok ()

mp def atomic twice (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  if v == 0 then return err ()
  match put (&mut c) v with
  | err e => return err e
  | ok _ =>
    c.vals[1] := v
    return ok ()

mp def atomic bound (c : &mut Cells) (v : UInt64) : Result Unit UInt64 := do
  let r := put (&mut c) v
  match r with
  | err e => return err e
  | ok _ => return ok v

mp def atomic relay (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  if v == 0 then return err ()
  return put (&mut c) v

#check @scan.atomic
#check @fill.atomic
#check @swap.atomic
#check @count.atomic
#check @twice.atomic
#check @bound.atomic
#check @relay.atomic
#check @relay.spec

/-- error: `Millipede.TestAtomic.early` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `c.vals[0]`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
mp def atomic early (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  c.vals[0] := v
  if c.set[0] then return err ()
  return ok ()

/-- error: `Millipede.TestAtomic.after` is marked `atomic`, but `return err ()`, which may give `err`, can follow the call of `Millipede.TestAtomic.put`, which writes `c` when it gives `ok`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
mp def atomic after (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  match put (&mut c) v with
  | err e => return err e
  | ok _ =>
    if v == 7 then return err ()
    return ok ()

mp def clear (c : &mut Cells) : Unit := do
  c.set[0] := false

/-- error: `Millipede.TestAtomic.plain` is marked `atomic`, but `return err ()`, which may give `err`, can follow the call of `Millipede.TestAtomic.clear`, which writes `c`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
mp def atomic plain (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  clear (&mut c)
  if v == 0 then return err ()
  return ok ()

/-- error: `Millipede.TestAtomic.late` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `c.vals[i]`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
mp def atomic late (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  for i in 0...<8 do
    if c.vals[i] == v then return err ()
    c.vals[i] := v
  return ok ()

/-- error: `Millipede.TestAtomic.word` is marked `atomic`, so it returns a `Result` -/
#guard_msgs in
mp def atomic word (c : &mut Cells) : UInt64 := c.vals[0]

/-- error: `Millipede.TestAtomic.pure` is marked `atomic`, but it has no exclusive parameter to keep -/
#guard_msgs in
mp def atomic pure (v : UInt64) : Result Unit UInt64 := if v == 0 then err () else ok v

/-- error: `Millipede.TestAtomic.span` is marked `atomic`, so it takes no exclusive slice or cursor, whose final value is not of its parameter's type -/
#guard_msgs in
mp def atomic span (s : &mut [UInt64]) : Result Unit Unit := do
  if s.len == 0 then return err ()
  return ok ()

-- the length of the arrays of the generic functions
variable {n : Nat}

-- a generic function may be atomic, and its clause binds the length before the parameters
mp def atomic setAt (a : &mut (Arr UInt64 n)) (i : usize) (v : UInt64) requires i < n :
    Result Unit Unit := do
  if v == 0 then return err ()
  a[i] := v
  return ok ()

#check @setAt.atomic

/-- error: `Millipede.TestAtomic.setLate` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `a[i]`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
mp def atomic setLate (a : &mut (Arr UInt64 n)) (i : usize) (v : UInt64) requires i < n :
    Result Unit Unit := do
  a[i] := v
  if v == 0 then return err ()
  return ok ()

end Millipede.TestAtomic
