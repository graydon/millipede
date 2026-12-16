module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
open Millipede

/-!
# Tests of generic structures and of generic functions that call generic functions

`Vec T n` is a structure with a type parameter `T` and a size parameter `n`, which its array field
names, and a ghost field. Its `Data` instance takes the one of `T`, and `Vec.layout_ty` states its
Core type as the type with placeholders at the arguments. `vlen` and `vget` are generic over `T`
and `n` and take a `Vec T n` by reference. `vlen2` and `vsetAt` call `vlen` and `vset` at their own
`T` and `n`, `vsetAt` under its own precondition and `vsetFirst` under a test, and `useSet` and
`useLen` call them at `Vec UInt64 16`. `Row T n` counts its elements by a word, so it may stand
for a type parameter: `outerLen` and `firstRowLen` call `vlen` and `vget` at `Row T n`, and
`useNested` calls `outerLen` at `Vec (Row UInt8 4) 3`. Every theorem of these functions is
proved, which `#mp_open` reports.

The guards check that a type whose field names a parameter that is neither a type nor a size is
refused, that a generic call at a type that holds a `usize` is refused, and that the Core type of
`Vec UInt64 16` is the structure of an array of 16 words and a size.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.MetaGenericStruct

/-- At most `n` elements of type `T`, the first `len` of `data`. -/
public structure Vec (T : Type) (n : Nat) where
  /-- the elements -/
  data : Arr T n
  /-- the number of elements held -/
  len : usize
  /-- they fit the array -/
  fits : len ≤ n
  deriving Data

-- the type of the elements
variable {T : Type}
-- the most elements a vector holds
variable {n m : Nat}

public mp def vlen (v : &(Vec T n)) : usize := v.len

public mp def vget (v : &(Vec T n)) (i : usize) requires i < n : T := v.data[i]

public mp def vset (v : &mut (Vec T n)) (i : usize) (x : T) requires i < n : Unit := do
  v.data[i] := x

mp def vlen2 (v : &(Vec T n)) : usize := vlen (&v)

mp def vsetAt (v : &mut (Vec T n)) (x : T) (i : usize) requires i < n : Unit := do
  vset (&mut v) i x

mp def vsetFirst (v : &mut (Vec T n)) (x : T) : Unit := do
  if 0 < n then
    vset (&mut v) 0 x

mp def useLen (v : &(Vec UInt64 16)) : usize := vlen2 (&v)

mp def useSet (v : &mut (Vec UInt64 16)) : Unit := do
  vsetAt (&mut v) 5 0
  vsetFirst (&mut v) 7

/-- At most `n` elements of type `T`, counted by a word. -/
public structure Row (T : Type) (n : Nat) where
  /-- the elements -/
  data : Arr T n
  /-- the number of elements held -/
  len : UInt64
  deriving Data

mp def rowLen (r : &(Row T n)) : UInt64 := r.len

mp def outerLen (v : &(Vec (Row T n) m)) : usize := vlen (&v)

mp def firstRowLen (v : &(Vec (Row T n) m)) requires 0 < m : UInt64 := do
  let r := vget (&v) 0
  r.len

mp def useNested (v : &(Vec (Row UInt8 4) 3)) : usize := outerLen (&v)

/-- info: every theorem of this module's functions is proved -/
#guard_msgs in
#mp_open

-- the Core type of `Vec UInt64 16` is its data fields at the arguments
example : Data.ty (Vec UInt64 16) =
    .struct (.cons (.arr (.scalar .u64) 16) (.cons (.scalar .usize) .nil)) false := by
  rw [Vec.layout_ty]; rfl

/-- error: the arguments of this instance of `Millipede.Tests.MetaGenericStruct.vlen` do not fit its parameters; a type parameter stands for a type that is not linear and holds no reference, slice or `usize` -/
#guard_msgs in
mp def lenOfSizes (v : &(Vec usize 4)) : usize := vlen (&v)

/-- A field whose type names a parameter that is neither a type nor a size. -/
public structure Flagged (wide : Bool) where
  /-- a word or a byte -/
  x : if wide then UInt64 else UInt8

/-- error: a field of `Millipede.Tests.MetaGenericStruct.Flagged` has a type that names its parameter `wide`, but a field's type may vary only with the type's type and size parameters -/
#guard_msgs in
mp def readFlag (f : &(Flagged true)) : Unit := ()

end Millipede.Tests.MetaGenericStruct
