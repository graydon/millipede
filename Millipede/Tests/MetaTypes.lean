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
numeral is a literal of its bits, and a contract reads an `Int64` as its integer. An `Int32` is
held as its 32-bit pattern, sign-extended in its word. A `UInt32` shifts as a word does, at 32 bits.
Every two integer types convert: with the obligation that the target holds the value where it may
not, without one where the target is wider, and by `bitsToInt64`, `bitsToUInt64`, `bitsToInt32`,
and `bitsToUInt32` between the bits of same-width types. -/

mp def int64Ops (x : Int64) (y : Int64) (z : Int64)
    requires -100 ≤ z ∧ z ≤ 100 ∧ y ≠ 0 ∧ y ≠ -1 : Bool := do
  let _ := z * -1; let _ := x >>> 1; let _ := x / y; x < -1

mp def int32Ops (x : Int32) (z : Int32) requires -100 ≤ z ∧ z ≤ 100 : Bool := do
  let _ := z * -1; let _ := x >>> 1; let _ := ~~~x; x < -1

mp def u32Shifts (x : UInt32) (k : UInt32) requires k < 32 : UInt32 := do
  let _ := x <<< k; x >>> 3

mp def bitCasts (w : UInt64) (s : Int64) (u : UInt32) (i : Int32) : UInt32 := do
  let _ := bitsToInt64 w; let _ := bitsToUInt64 s; let _ := bitsToInt32 u; bitsToUInt32 i

mp def widenConvs (b : UInt8) (u : UInt32) (i : Int32) : Int64 := do
  let _ := b.toUInt32; let _ := b.toInt32; let _ := b.toInt64; let _ := u.toUInt64
  let _ := u.toUsize; let _ := u.toInt64; i.toInt64

mp def i32NonNegConvs (i : Int32) requires 0 ≤ i : usize := do
  let _ := i.toUInt32; let _ := i.toUInt64; i.toUsize

mp def narrowToUInt32 (w : UInt64) (s : usize) (i : Int64)
    requires w < 2 ^ 32 ∧ s < 4294967296 ∧ 0 ≤ i ∧ i ≤ 4294967295 : UInt32 := do
  let _ := w.toUInt32; let _ := s.toUInt32; let _ := i.toUsize; i.toUInt32

mp def narrowToInt32 (u : UInt32) (w : UInt64) (s : usize) (i : Int64)
    requires u < 2147483648 ∧ w < 2147483648 ∧ s < 2147483648 ∧
      -2147483648 ≤ i ∧ i ≤ 2147483647 : Int32 := do
  let _ := u.toInt32; let _ := w.toInt32; let _ := s.toInt32; i.toInt32

mp def narrowToByte (u : UInt32) (i32 : Int32) (i64 : Int64)
    requires u < 256 ∧ 0 ≤ i32 ∧ i32 < 256 ∧ 0 ≤ i64 ∧ i64 < 256 : UInt8 := do
  let _ := u.toUInt8; let _ := i32.toUInt8; i64.toUInt8

/-- error: a negative numeral is signed, but UInt64 is expected -/
#guard_msgs in
mp def negWord (x : UInt64) : UInt64 := x + -1

/--
error: checked arithmetic applies to unsigned types; a signed type's arithmetic has the obligation that its result fits
-/
#guard_msgs in
mp def checkedSigned (x : Int64) : Result Unit Int64 := x +? 1

end MetaTypes
