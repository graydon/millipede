module

public import Millipede.Meta
open Millipede

/-!
# Tests of type indices, declared linearity, units, parents and constructors of several fields

A door's state is a type index, so closing an open door and finishing a closed one prove as any
function does, and passing an open door where a closed one is expected is refused. A door is
linear, so using one twice, dropping one, or reading its field and then using it whole is
refused. `replace` takes a linear token out of a structure and puts another in its place.
Quantities in nanoseconds and microseconds, and in kibibytes and kilobytes, convert by exact
factors and are refused when mixed, multiplied together or converted across dimensions. A field
of a parent is read through `extends`, and an enum constructor of two fields is built and taken
apart. Ghost data works at every index of an indexed structure and in a linear one: a `Span u`
is ordered and a `Ticket` is below 100, which proves the obligations of the functions over them.

The suite has caught a seeded bug: when `Moved.drop` in `Compile/Borrow.lean` rebuilt the state
without the place a `replace` had read, every `replace` of a linear part was refused by the Core
check. Each refusal below is a seeded breach of a rule; deleting its check from
`Meta/Linear.lean` or `Meta/Quantity.lean` makes its `#guard_msgs` fail.
`doubleTime`'s normal form comes from its typed term, which its trace shows: when typed terms
refused types with indices, the trace gave the refusal and its `#guard_msgs` failed, and
`swapToken`'s trace fails in the same way when typed terms refuse `replace`.
-/

set_option experimental.vcgen true

namespace MetaIndices

/-- The meaning of a Core function on arguments in an environment without callees. -/
@[expose] public def runCoreFn (f : Core.Fn) (args : List Core.Val) : Option Core.CallResult :=
  Core.Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ f args []

/-! ## Typestate -/

public inductive DoorState where
  | opened
  | closed

public structure Door (state : DoorState) where
  handle : UInt64
  deriving Linear, Data

mp def openDoor (h : UInt64) : Door .opened := ⟨h⟩

mp def closeDoor (d : Door .opened) : Door .closed := do
  let ⟨h⟩ := d
  ⟨h⟩

mp def finish (d : Door .closed) : UInt64 := do
  let ⟨h⟩ := d
  h

mp def cycle (h : UInt64) : UInt64 := finish (closeDoor (openDoor h))

-- taking a door apart without naming its field uses it up
mp def discard (d : Door .closed) : Unit := do
  let ⟨_⟩ := d

#check (cycle.denote_eq : cycle.DenoteEq)
#check (cycle.safe : cycle.SafeGoal)
#check (closeDoor.safe : closeDoor.SafeGoal)
example : cycle 5 = some 5 := by with_unfolding_all decide
-- every index has the Core type of the structure of one word, declared linear
#check (Door.layout_ty : ∀ state, Data.ty (Door state) = .struct (.cons (.scalar .u64) .nil) true)

/--
error: this expression has type Door DoorState.opened, but Door DoorState.closed is expected
-/
#guard_msgs in
mp def wrongState (h : UInt64) : UInt64 := finish (openDoor h)

/-- error: `d` is used after it was moved -/
#guard_msgs in
mp def twice (d : Door .closed) : UInt64 := finish d +% finish d

/-- error: the linear value of `d`, of type Door DoorState.closed, is never used -/
#guard_msgs in
mp def dropped (d : Door .closed) : UInt64 := 0

/-- error: `d` is used after it was taken apart -/
#guard_msgs in
mp def peekThenUse (d : Door .closed) : UInt64 := do
  let h := d.handle
  h +% finish d

/-- error: `d` is moved on one branch and not on the other, but a linear value is used the same on every path -/
#guard_msgs in
mp def oneBranch (c : Bool) (d : Door .closed) : UInt64 := do
  let mut n : UInt64 := 0
  if c then n := finish d
  n

/-- error: `Linear` is derived before `Data`, as in `deriving Linear, Data`, so that the Core type of `MetaIndices.Late` is linear -/
#guard_msgs in
public structure Late where
  x : UInt64
  deriving Data, Linear

/-! ## A file handle

`closeFile` calls the world, so it has no normal form, and its safety rests on the interval
analysis; the type of its argument still says the file is open. -/

public inductive FileState where
  | opened
  | closed

public structure File (state : FileState) where
  fd : UInt64
  deriving Linear, Data

mp extern c "close" closeRaw (fd : UInt64) : UInt64

#guard_msgs (drop warning) in
mp def closeFile (f : File .opened) : UInt64 := do
  let ⟨fd⟩ := f
  closeRaw fd

/-- error: this expression has type File FileState.closed, but File FileState.opened is expected -/
#guard_msgs in
mp def closeTwice (f : File .closed) : UInt64 := closeFile f

/-! ## Taking a linear value out of a part -/

public structure Token where
  serial : UInt64
  deriving Linear, Data

public structure Holder where
  tok : Token
  count : UInt64
  deriving Data

mp def spend (t : Token) : UInt64 := do
  let ⟨serial⟩ := t
  serial

-- a typed term covers `replace`, the old value read and the place assigned under it
/--
trace: [mp.translate] MetaIndices.swapToken: the normal form fun h =>
      have old := h.tok;
      have h := { tok := { serial := h.count }, count := h.count };
      do
      let r ← spend old
      pure (r, h)
-/
#guard_msgs in
set_option trace.mp.translate true in
public mp def swapToken (h : &mut Holder) : UInt64 := do
  let old := replace h.tok ⟨h.count⟩
  spend old

#check (swapToken.denote_eq : swapToken.DenoteEq)
#check (swapToken.safe : swapToken.SafeGoal)

/-- error: a linear value of type MetaIndices.Token is taken out of a part of `h` or a reference only by `let x := replace p e`, which puts `e` in its place -/
#guard_msgs in
mp def stealToken (h : &mut Holder) : UInt64 := spend h.tok

/-- error: assigning a part of `h` drops its linear value; take the value out with `let x := replace p e` -/
#guard_msgs in
mp def overwrite (h : &mut Holder) : Unit := do
  h.tok := ⟨1⟩

/-! ## Units of measure -/

public inductive Dim where
  | time
  | bytes

public abbrev ns : Measure Dim := ⟨.time, 1⟩
public abbrev us : Measure Dim := ⟨.time, 1000⟩
public abbrev ms : Measure Dim := ⟨.time, 1000000⟩
public abbrev B : Measure Dim := ⟨.bytes, 1⟩
public abbrev KiB : Measure Dim := ⟨.bytes, 1024⟩
public abbrev kB : Measure Dim := ⟨.bytes, 1000⟩

mp def usToNs (t : Q us) requires t.val.toNat ≤ 18446744073709551 : Q ns := Q.conv t

mp def nsToMs (t : Q ns) : Q ms := Q.conv t

mp def deadline (now : Q ns) (timeout : Q us) requires timeout.val.toNat ≤ 18446744073709551 :
    Q ns := now +% usToNs timeout

mp def expired (now : Q ns) (due : Q ns) : Bool := due ≤ now

mp def ticks (span : Q us) (step : Q us) requires step.val ≠ 0 : UInt64 := span / step

mp def triple (t : Q ns) : Q ns := 3 *% t

mp def kibToBytes (n : Q KiB) requires n.val.toNat < 2 ^ 50 : Q B := Q.conv n

mp def addSizes (a : Q kB) (b : Q kB) requires a.val.toNat + b.val.toNat < 2 ^ 64 : Q kB :=
  a + b

#check (deadline.safe : deadline.SafeGoal)
#check (kibToBytes.safe : kibToBytes.SafeGoal)
#check (addSizes.safe : addSizes.SafeGoal)
#check (ticks.denote_eq : ticks.DenoteEq)
example : (usToNs ⟨3⟩).map (·.val) = some 3000 := by with_unfolding_all decide
example : (nsToMs ⟨2999999⟩).map (·.val) = some 2 := by with_unfolding_all decide
example : (deadline ⟨5⟩ ⟨2⟩).map (·.val) = some 2005 := by with_unfolding_all decide
-- a quantity is the structure of its word in Core, whatever its unit
example : runCoreFn usToNs.core [.agg [.u64 4]] = some ⟨.agg [.u64 4000], [], []⟩ := by
  with_unfolding_all decide

/-- error: this combines a quantity in Q ns and one in Q us, whose units differ; convert one with `Q.conv` -/
#guard_msgs in
mp def mixTimes (a : Q ns) (b : Q us) : Q ns := a +% b

/-- error: this compares a quantity in Q KiB and one in Q kB, whose units differ; convert one with `Q.conv` -/
#guard_msgs in
mp def mixSizes (a : Q KiB) (b : Q kB) : Bool := a < b

/-- error: this expression has type Q ms, but Q ns is expected -/
#guard_msgs in
mp def passWrong (t : Q ms) : Bool := expired t t

/-- error: this combines a quantity in Q ns with a plain number; give the number a unit with `⟨n⟩` -/
#guard_msgs in
mp def plusPlain (t : Q ns) : Q ns := t +% 1

/-- error: the product of two quantities has no unit, because Millipede has no algebra of dimensions; multiply a quantity by a plain number -/
#guard_msgs in
mp def square (t : Q ns) : Q ns := t *% t

/-- error: Q ms and Q KiB measure different dimensions, so no factor converts one into the other -/
#guard_msgs in
mp def timeToBytes (t : Q ms) : Q KiB := Q.conv t

/-- error: no whole factor converts Q KiB into Q kB -/
#guard_msgs in
mp def inexact (n : Q KiB) : Q kB := Q.conv n

/-! ## Ghost data in indexed and linear structures

A span of times in one unit is ordered, and a ticket is linear and below 100. The proposition
of each is an obligation where the value is built and a fact where it is read, at every index. -/

public structure Span (u : Measure Dim) where
  lo : UInt64
  hi : UInt64
  ordered : lo ≤ hi
  deriving Data

-- a typed term covers a type with indices, so the normal form comes from the translation
/-- trace: [mp.translate] MetaIndices.doubleTime: the normal form fun t => pure { val := t.val + t.val } -/
#guard_msgs in
set_option trace.mp.translate true in
public mp def doubleTime (t : Q ns) : Q ns := t +% t

mp def spanOf (a : UInt64) : Span us := ⟨a, a +% 0⟩

mp def width (s : &(Span us)) : UInt64 := s.hi - s.lo

public structure Ticket where
  n : UInt64
  small : n < 100
  deriving Linear, Data

mp def redeem (t : Ticket) : UInt64 := do
  let ⟨n⟩ := t
  n + 1

#check (width.safe : width.SafeGoal)
#check (redeem.safe : redeem.SafeGoal)
#check (spanOf.denote_eq : spanOf.DenoteEq)
#check (Span.layout_ty : ∀ u, Data.ty (Span u) = .struct (.cons (.scalar .u64) (.cons (.scalar .u64) .nil)) false)

/-- error: the linear value of `t`, of type MetaIndices.Ticket, is never used -/
#guard_msgs in
mp def lose (t : Ticket) : UInt64 := 0

/-! ## Parents and constructors of several fields -/

public structure Point where
  x : UInt64
  y : UInt64
  deriving Data

public structure Pixel extends Point where
  color : UInt8
  deriving Data

mp def pixelSum (p : &Pixel) : UInt64 := p.x +% p.y +% p.color.toUInt64

mp def nudge (p : &mut Pixel) : Unit := do
  p.x := p.x +% 1

public inductive Shape where
  | dot
  | rect (w h : UInt64)
  deriving Data

mp def area (s : &Shape) : UInt64 := do
  match s with
  | .dot => return 0
  | .rect w h => return w *% h

mp def square2 (n : UInt64) : Shape := .rect n n

#check (pixelSum.denote_eq : pixelSum.DenoteEq)
#check (nudge.denote_eq : nudge.DenoteEq)
#check (area.denote_eq : area.DenoteEq)
example : pixelSum ⟨⟨1, 2⟩, 3⟩ = some 6 := by with_unfolding_all decide
example : area (.rect 3 4) = some 12 := by with_unfolding_all decide

/-- error: `MetaIndices.Shape.rect` has 2 fields, but the pattern names 1 -/
#guard_msgs in
mp def badPattern (s : &Shape) : UInt64 := do
  match s with
  | .dot => return 0
  | .rect w => return w

end MetaIndices

/-! ### MetaEnumRecord -/

/-!
# Enum fields in records and multi-callee agreement

Pure and effectful functions that take a record holding an enum field and lend it onward to a
callee prove `safe` and `contract` without splitting enums that have `Data.Fits`, whether the enum
lives directly in a record, behind nested records, in an array, beside ghost fields, or inside a
`Result`. An enum without `Data.Fits` (`BigE`, holding a `usize`) is split only on that enum
field. `stepByte` lends a record mixing `Part : Type` (six constructors) and `usize` fields to six
callees, three concrete and three generic, testing fast elaboration of `safe` and `contract`.
-/

namespace Millipede.Tests.MetaEnumRecord

/-- A six-arm enumeration with `Data.Fits`. -/
public inductive Part where
  | a | b | c | d | e | f
  deriving Data

/-- A record holding an enum field and a byte. -/
public structure R where
  /-- the enum state -/
  p : Part
  /-- a byte -/
  x : UInt8
  deriving Data

/-- A record holding another record with an enum field. -/
public structure Big where
  /-- nested record -/
  r : R
  /-- a word -/
  y : UInt64
  deriving Data

/-- A record holding an array of enums. -/
public structure ArrWrap where
  /-- the array of enums -/
  xs : Arr Part 4
  /-- a byte -/
  n : UInt8
  deriving Data

/-- A record whose ghost field precedes an enum field. -/
public structure GhostLast where
  /-- the bounded byte -/
  n : UInt8
  /-- the ghost bound -/
  lt : n < 100
  /-- the enum field after the ghost field -/
  p : Part
  deriving Data

/-- An enum carrying a `usize` payload, so it has no `Data.Fits` instance. -/
public inductive BigE where
  | zero
  | size (n : usize)
  deriving Data

/-- A record carrying an enum without `Data.Fits`. -/
public structure BigEWrap where
  /-- the un-fitted enum -/
  e : BigE
  /-- a boolean flag -/
  flag : Bool
  deriving Data

/-- A sum whose payload holds a record holding an enum. -/
public inductive OuterE where
  | empty
  | wrap (r : R)
  | pair (p : Part) (u : UInt64)
  deriving Data

/-- A record combining nested enum payloads, an array of records and a `Result`. -/
public structure OuterWrap where
  /-- nested enum -/
  oe : OuterE
  /-- array of records -/
  arr : Arr R 4
  /-- result holding enum and record -/
  res : Result Part R
  deriving Data

/-- A state record mixing a six-constructor enum with `usize` fields, like a decoder state. -/
public structure Vars where
  /-- decoder phase -/
  state : Part
  /-- current offset -/
  off : usize
  /-- current position -/
  pos : usize
  deriving Data

mp def leafBig (r : &mut Big) : UInt8 := r.r.x
mp def outerBig (r : &mut Big) : UInt8 := leafBig (&mut r)

#check (outerBig.safe : outerBig.SafeGoal)
#check (outerBig.contract : outerBig.Contract)

mp def leafArr (a : &mut ArrWrap) : UInt8 := a.n
mp def outerArr (a : &mut ArrWrap) : UInt8 := leafArr (&mut a)

#check (outerArr.safe : outerArr.SafeGoal)
#check (outerArr.contract : outerArr.Contract)

mp def leafGhost (g : &mut GhostLast) : UInt8 := g.n
mp def outerGhost (g : &mut GhostLast) : UInt8 := leafGhost (&mut g)

#check (outerGhost.safe : outerGhost.SafeGoal)
#check (outerGhost.contract : outerGhost.Contract)

mp def leafBigE (w : &mut BigEWrap)
    requires (match w.e with | .zero => True | .size n => n < 100) : Bool := w.flag
mp def outerBigE (w : &mut BigEWrap)
    requires (match w.e with | .zero => True | .size n => n < 50) : Bool := leafBigE (&mut w)

#check (outerBigE.safe : outerBigE.SafeGoal)
#check (outerBigE.contract : outerBigE.Contract)

mp def leafRes (r : Result UInt8 Part) : UInt8 :=
  match r with
  | .ok p => match p with | .a => 1 | _ => 2
  | .err e => e
mp def outerRes (r : Result UInt8 Part) : UInt8 := leafRes r

#check (outerRes.safe : outerRes.SafeGoal)
#check (outerRes.contract : outerRes.Contract)

mp def leafOuter (w : &mut OuterWrap) : UInt8 := w.arr[0].x
mp def callOuter (w : &mut OuterWrap) : UInt8 := leafOuter (&mut w)

#check (callOuter.safe : callOuter.SafeGoal)
#check (callOuter.contract : callOuter.Contract)

variable {n : Nat}

mp def f0 (v : &mut Vars) requires v.off < 100 ∧ v.pos < 100
    ensures v'.off < 100 ∧ v'.pos < 100 : UInt8 := 0
mp def f1 (v : &mut Vars) requires v.off < 100 ∧ v.pos < 100
    ensures v'.off < 100 ∧ v'.pos < 100 : UInt8 := 1
mp def f2 (v : &mut Vars) requires v.off < 100 ∧ v.pos < 100
    ensures v'.off < 100 ∧ v'.pos < 100 : UInt8 := 2
mp def f3 (a : &(Arr UInt8 n)) (v : &mut Vars) requires v.off < 100 ∧ v.pos < 100
    ensures v'.off < 100 ∧ v'.pos < 100 : UInt8 := 3
mp def f4 (a : &(Arr UInt8 n)) (v : &mut Vars) requires v.off < 100 ∧ v.pos < 100
    ensures v'.off < 100 ∧ v'.pos < 100 : UInt8 := 4
mp def f5 (a : &(Arr UInt8 n)) (v : &mut Vars) requires v.off < 100 ∧ v.pos < 100
    ensures v'.off < 100 ∧ v'.pos < 100 : UInt8 := 5

mp def stepByte (a : &(Arr UInt8 8)) (v : &mut Vars)
    requires v.off < 100 ∧ v.pos < 100 : UInt8 := do
  let x0 := f0 (&mut v)
  let _ := f1 (&mut v)
  let _ := f2 (&mut v)
  let _ := f3 (&a) (&mut v)
  let _ := f4 (&a) (&mut v)
  let _ := f5 (&a) (&mut v)
  return x0

#check (stepByte.safe : stepByte.SafeGoal)
#check (stepByte.contract : stepByte.Contract)

end Millipede.Tests.MetaEnumRecord
