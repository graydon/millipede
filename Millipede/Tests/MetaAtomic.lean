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

The refusals name the write and the return of `err` after it: a write before a validation, the
`ok` path of an atomic call before an `err`, the call of a function that is not atomic, and a write
in a loop whose next iteration may return `err`. A function without a `Result`, without an
exclusive parameter, or with a cursor is refused too.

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

public mp def atomic put (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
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
public mp def atomic early (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  c.vals[0] := v
  if c.set[0] then return err ()
  return ok ()

/-- error: `Millipede.TestAtomic.after` is marked `atomic`, but `return err ()`, which may give `err`, can follow the call of `Millipede.TestAtomic.put`, which writes `c` when it gives `ok`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic after (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  match put (&mut c) v with
  | err e => return err e
  | ok _ =>
    if v == 7 then return err ()
    return ok ()

public mp def clear (c : &mut Cells) : Unit := do
  c.set[0] := false

/-- error: `Millipede.TestAtomic.plain` is marked `atomic`, but `return err ()`, which may give `err`, can follow the call of `Millipede.TestAtomic.clear`, which writes `c`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic plain (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  clear (&mut c)
  if v == 0 then return err ()
  return ok ()

/-- error: `Millipede.TestAtomic.late` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `c.vals[i]`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic late (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  for i in 0...<8 do
    if c.vals[i] == v then return err ()
    c.vals[i] := v
  return ok ()

/-- error: `Millipede.TestAtomic.word` is marked `atomic`, so it returns a `Result` -/
#guard_msgs in
public mp def atomic word (c : &mut Cells) : UInt64 := c.vals[0]

/-- error: `Millipede.TestAtomic.pure` is marked `atomic`, but it has no exclusive parameter to keep -/
#guard_msgs in
public mp def atomic pure (v : UInt64) : Result Unit UInt64 := if v == 0 then err () else ok v

/--
error: `Millipede.TestAtomic.span` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `c`; validate before the first write, and call an atomic function last or `match` on its result
-/
#guard_msgs in
public mp def atomic span (c : &mut Cursor UInt8) : Result Unit Unit := do
  if 0 < c.len then
    c.advance 1
    return err ()
  return ok ()

/-- An inner pair of words. This is data. -/
public structure Inner where
  /-- first field -/
  a : UInt64
  /-- second field -/
  b : UInt64
  deriving Data

/-- An outer record holding a nested record and a word. This is data. -/
public structure Outer where
  /-- nested record -/
  inner : Inner
  /-- outer field -/
  c : UInt64
  deriving Data

public mp def atomic setField (x : &mut UInt64) (v : UInt64) : Result Unit Unit := do
  if v == 0 then return err ()
  x := v
  return ok ()

#check setField.atomic

mp def atomic lendField (o : &mut Outer) (v : UInt64) : Result Unit Unit :=
  setField (&mut o.c) v

#check lendField.atomic
#check lendField.spec

mp def atomic lendNested (o : &mut Outer) (v : UInt64) : Result Unit Unit :=
  setField (&mut o.inner.b) v

#check lendNested.atomic
#check lendNested.spec

mp def atomic matchField (o : &mut Outer) (v : UInt64) : Result Unit UInt64 := do
  match setField (&mut o.c) v with
  | ok _ =>
    o.inner.a := v
    return ok o.c
  | err _ => return err ()

#check matchField.atomic
#check matchField.spec

public mp def bumpField (x : &mut UInt64) (v : UInt64) : Result Unit Unit := do
  x := v
  if v == 0 then return err ()
  return ok ()

/-- error: `Millipede.TestAtomic.badFieldWrite` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `o.c`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic badFieldWrite (o : &mut Outer) (v : UInt64) : Result Unit Unit := do
  o.c := v
  return err ()

/-- error: `Millipede.TestAtomic.badFieldCallee` is marked `atomic`, but the result `bumpField …`, which may give `err`, can follow the call of `Millipede.TestAtomic.bumpField`, which writes `o`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic badFieldCallee (o : &mut Outer) (v : UInt64) : Result Unit Unit :=
  bumpField (&mut o.c) v

/-- error: `Millipede.TestAtomic.badSeqField` is marked `atomic`, but `return setField …`, which may give `err`, can follow the call of `Millipede.TestAtomic.setField`, which writes `o` when it gives `ok`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic badSeqField (o : &mut Outer) (v : UInt64) : Result Unit Unit := do
  match setField (&mut o.c) v with
  | ok _ => return setField (&mut o.inner.b) v
  | err _ => return err ()

end Millipede.TestAtomic

/-! ### MetaAtomicSlice -/

/-!
# Atomic callees lent a cut slice

An atomic function may lend a cut of an exclusive place, `&mut a[lo...<hi]`, or of an exclusive
slice it holds, to an atomic callee, and `mp def` proves that on `err` the place is as it was. The
callee gives the cut's elements back unchanged, and `grind` reads the caller's write-back of them
as the array it lent by `Atomic.cut_restore` and `Atomic.toList_injective`.

`fill` is the callee. `middle` returns its result as it is, `tail` cuts the slice it holds, `append`
counts what it wrote in a second parameter on the `ok` path, and `plain` is not atomic but states
the same clause in its `ensures`, which the automation proves from the callee's contract. A call
that may give `err` after a cut was written is still refused: `twoCuts` lends two cuts in turn, and
the second may fail after the first was filled.

The suite catches a seeded bug: with the grind pattern of `Atomic.cut_restore` removed, the
theorems `middle.atomic`, `tail.atomic`, `append.atomic` and `plain.spec` are left unproved, and
`#mp_open` lists them.
-/


namespace Millipede.TestAtomicSlice

-- set every byte of `s` to `v`, or give `err` when `s` is empty or holds `v` already
public mp def atomic fill (s : &mut [UInt8]) (v : UInt8) : Result Unit Unit := do
  if s.len == 0 then return err ()
  for i in 0...<min s.len 64 do
    if s[i] == v then return err ()
  for i in 0...<min s.len 64 do
    s[i] := v
  return ok ()

mp def atomic middle (a : &mut Arr UInt8 64) (lo hi : usize) (v : UInt8) : Result Unit Unit := do
  if hi < lo || 64 < hi then return err ()
  return fill (&mut a[lo...<hi]) v

mp def atomic tail (s : &mut [UInt8]) (lo : usize) (v : UInt8) : Result Unit Unit := do
  if s.len < lo then return err ()
  return fill (&mut s[lo...<s.len]) v

mp def atomic append (a : &mut Arr UInt8 64) (used : &mut usize) (n : usize) (v : UInt8)
    requires used ≤ 64 ensures used' ≤ 64 : Result Unit Unit := do
  if 64 - used < n then return err ()
  let start := used
  match fill (&mut a[start...<start + n]) v with
  | err e => return err e
  | ok _ =>
    used := start + n
    return ok ()

mp def plain (a : &mut Arr UInt8 64) (lo hi : usize) (v : UInt8)
    ensures ∀ e, result = err e → a' = a : Result Unit Unit := do
  if hi < lo || 64 < hi then return err ()
  return fill (&mut a[lo...<hi]) v

#check (middle.atomic)
#check (tail.atomic)
#check (append.atomic)
#check (plain.spec)

/-- error: `Millipede.TestAtomicSlice.twoCuts` is marked `atomic`, but `return fill …`, which may give `err`, can follow the call of `Millipede.TestAtomicSlice.fill`, which writes `a` when it gives `ok`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic twoCuts (a : &mut Arr UInt8 64) (v : UInt8) : Result Unit Unit := do
  match fill (&mut a[0...<8]) v with
  | err e => return err e
  | ok _ => return fill (&mut a[8...<16]) v

/-- info: every theorem of this module's functions is proved -/
#guard_msgs in
#mp_open

end Millipede.TestAtomicSlice
