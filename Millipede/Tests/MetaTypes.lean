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

@[expose] public section

namespace MetaTypes

/-- A word, by another name. -/
abbrev Word := UInt64
/-- An array of four bytes. -/
abbrev Buf := Arr UInt8 4
/-- The capability to write to the standard output. -/
abbrev Out := Cap "stdio.out"
/-- A cursor over bytes. -/
abbrev Bytes := Cursor UInt8
/-- A size. -/
abbrev Length := Nat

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
def Opaque : Type := UInt64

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

end MetaTypes
