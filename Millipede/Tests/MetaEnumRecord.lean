module

public import Millipede.Meta
open Millipede

/-!
# Enum fields in records and multi-callee agreement

Pure and effectful functions that take a record holding an enum field and lend it onward to a
callee prove `safe` and `contract` without splitting enums that have `Data.Fits`, whether the enum
lives directly in a record, behind nested records, in an array, beside ghost fields, or inside a
`Result`. An enum without `Data.Fits` (`BigE`, holding a `usize`) is split only on that enum
field. `stepByte` lends a record mixing `Part : Type` (six constructors) and `usize` fields to six
callees, three concrete and three generic, testing fast elaboration of `safe` and `contract`.
-/

set_option experimental.vcgen true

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
