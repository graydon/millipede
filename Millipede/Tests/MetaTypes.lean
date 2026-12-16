module

public import Millipede.Meta.Program
open Millipede

/-!
# Tests of the types a signature names

Lean elaborates each type that a signature or a `let` writes, and `mp def` reads the elaborated
type, so a type written through an `abbrev` or a name that `open … renaming` gives is the type it
stands for. Each function below has a twin, named with `Plain`, that writes the same types in their
usual spelling, and the examples after them check that each pair has the same Core signature and,
but for `say`, which calls an extern, the same type of its normal form. `bump` names a word through an `abbrev`, `first` a reference to an array through one,
`second` an array through a renamed `Arr`, `say` a capability through one, which covers the class of the extern it calls, and `skip` a cursor
through one. `fill` is generic over a size whose section variable has the type `Length`, an
`abbrev` of `Nat`. The types that are not Millipede types stay refused, with the error at the
type.

Reading the head constant of a type without unfolding an `abbrev` refuses `bump`, `first` and
`say`, and so does reading a cursor without unfolding one for `skip`. Reading a generic parameter's
kind from its type without unfolding an `abbrev` makes `fill` not generic, so its length names an
unknown variable.
-/

set_option experimental.vcgen true

namespace MetaTypes

/-- A word, by another name. -/
public abbrev Word := UInt64
/-- An array of four bytes. -/
public abbrev Buf := Arr UInt8 4
/-- The capability to write to the standard output. -/
public abbrev Out := Cap "stdio.out"
/-- A cursor over bytes. -/
public abbrev Bytes := Cursor UInt8
/-- A size. -/
public abbrev Length := Nat

mp def bump (x : Word) : Word := x +% 1
mp def bumpPlain (x : UInt64) : UInt64 := x +% 1

mp def first (b : &Buf) : UInt8 := b[0]
mp def firstPlain (b : &Arr UInt8 4) : UInt8 := b[0]

section
open Millipede renaming Arr → Row

mp def second (b : &mut Row UInt8 4) : Unit := do
  b[1] := 7

end

mp def secondPlain (b : &mut Arr UInt8 4) : Unit := do
  b[1] := 7

mp extern c "mp_types_put" put (b : UInt64) effects [stdio.out] : UInt64

mp def say (out : &Out) : Unit := do
  let _ := put 1
mp def sayPlain (out : &Cap "stdio.out") : Unit := do
  let _ := put 1

mp def skip (c : &mut Bytes) : Unit := c.advance 0
mp def skipPlain (c : &mut Cursor UInt8) : Unit := c.advance 0

section
-- the length of an array
variable {m : Length}

mp def fill (a : &mut Arr UInt8 m) : Unit := do
  for i in 0...<m do
    a[i] := 0

end

section
-- the length of an array
variable {m : Nat}

mp def fillPlain (a : &mut Arr UInt8 m) : Unit := do
  for i in 0...<m do
    a[i] := 0

end

-- each function and its twin have the same Core signature and the same normal form's type
example : bump.sig = bumpPlain.sig ∧ type_of% @bump = type_of% @bumpPlain := ⟨rfl, rfl⟩
example : first.sig = firstPlain.sig ∧ type_of% @first = type_of% @firstPlain := ⟨rfl, rfl⟩
example : second.sig = secondPlain.sig ∧ type_of% @second = type_of% @secondPlain := ⟨rfl, rfl⟩
example : say.sig = sayPlain.sig := rfl
example : skip.sig = skipPlain.sig ∧ type_of% @skip = type_of% @skipPlain := ⟨rfl, rfl⟩
example : fill.sig = fillPlain.sig ∧ type_of% @fill = type_of% @fillPlain := ⟨rfl, rfl⟩

/-- A word that is not unfolded, because it is a definition and not an `abbrev`. -/
@[expose] public def Opaque : Type := UInt64

/-- error: `MetaTypes.Opaque` is not a Millipede type -/
#guard_msgs in
mp def hidden (x : Opaque) : UInt64 := 0

/--
error: this type is not a Millipede type:
  Nat → Nat
-/
#guard_msgs in
mp def fn (x : Nat → Nat) : Unit := ()

/-- error: Unknown identifier `Foo` -/
#guard_msgs in
mp def unknown (x : &mut Foo UInt8) : Unit := ()

/-! The signed and 32-bit integers. An `Int64` is held as its two's-complement bits, so a negative
numeral is a literal of its bits, and a contract reads an `Int64` as its integer. A conversion
between `Int64` and a word either keeps the integer, with the obligation that the target holds it,
or reinterprets the bits. -/

mp def negate (x : Int64) requires -100 ≤ x ∧ x ≤ 100 : Int64 := x * -1
mp def half (x : Int64) : Int64 := x >>> 1
mp def quot (x : Int64) (y : Int64) requires y ≠ 0 ∧ y ≠ -1 : Int64 := x / y
mp def below (x : Int64) : Bool := x < -1
mp def wide (x : UInt32) : UInt64 := x.toUInt64
mp def narrow (x : UInt64) requires x < 2 ^ 32 : UInt32 := x.toUInt32
mp def signedOf (x : UInt64) : Int64 := bitsToInt64 x
mp def wordOf (x : Int64) : UInt64 := bitsToUInt64 x
mp def toSize (x : Int64) requires 0 ≤ x ∧ x ≤ 4294967295 : usize := x.toUsize

/-! An `Int32` is held as its 32-bit pattern, sign-extended in its word. -/

mp def negate32 (x : Int32) requires -100 ≤ x ∧ x ≤ 100 : Int32 := x * -1
mp def half32 (x : Int32) : Int32 := x >>> 1
mp def below32 (x : Int32) : Bool := x < -1
mp def flip32 (x : Int32) : Int32 := ~~~x
mp def wide32 (x : Int32) : Int64 := x.toInt64
mp def narrow32 (x : Int64) requires -2147483648 ≤ x ∧ x ≤ 2147483647 : Int32 := x.toInt32

/-! A `UInt32` shifts as a word does, at 32 bits. Every two integer types convert: with the
obligation that the target holds the value where it may not, without one where the target is
wider, and by `bitsToInt32` and `bitsToUInt32` between the bits of the 32-bit types. -/

mp def shl32 (x : UInt32) (k : UInt32) requires k < 32 : UInt32 := x <<< k
mp def shr32 (x : UInt32) : UInt32 := x >>> 3
mp def byteTo32 (x : UInt8) : UInt32 := x.toUInt32
mp def byteToInt32 (x : UInt8) : Int32 := x.toInt32
mp def byteToInt64 (x : UInt8) : Int64 := x.toInt64
mp def u32ToInt64 (x : UInt32) : Int64 := x.toInt64
mp def u32ToSize (x : UInt32) : usize := x.toUsize
mp def sizeTo32 (x : usize) requires x < 4294967296 : UInt32 := x.toUInt32
mp def i64To32 (x : Int64) requires 0 ≤ x ∧ x < 4294967296 : UInt32 := x.toUInt32
mp def i32ToU32 (x : Int32) requires 0 ≤ x : UInt32 := x.toUInt32
mp def u32ToI32 (x : UInt32) requires x < 2147483648 : Int32 := x.toInt32
mp def wordToI32 (x : UInt64) requires x < 2147483648 : Int32 := x.toInt32
mp def sizeToI32 (x : usize) requires x < 2147483648 : Int32 := x.toInt32
mp def i32ToWord (x : Int32) requires 0 ≤ x : UInt64 := x.toUInt64
mp def i32ToSize (x : Int32) requires 0 ≤ x : usize := x.toUsize
mp def u32ToByte (x : UInt32) requires x < 256 : UInt8 := x.toUInt8
mp def i32ToByte (x : Int32) requires 0 ≤ x ∧ x < 256 : UInt8 := x.toUInt8
mp def i64ToByte (x : Int64) requires 0 ≤ x ∧ x < 256 : UInt8 := x.toUInt8
mp def bits32 (x : UInt32) : Int32 := bitsToInt32 x
mp def unbits32 (x : Int32) : UInt32 := bitsToUInt32 x

/-- error: a negative numeral is signed, but UInt64 is expected -/
#guard_msgs in
mp def negWord (x : UInt64) : UInt64 := x + -1

/--
error: checked arithmetic applies to unsigned types; a signed type's arithmetic has the obligation that its result fits
-/
#guard_msgs in
mp def checkedSigned (x : Int64) : Result Unit Int64 := x +? 1

end MetaTypes
