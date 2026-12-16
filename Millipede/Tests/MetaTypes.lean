module

public import Millipede.Meta.Program
public import Millipede.Meta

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

/-! ### MetaLayout -/

/-!
# Tests of layout descriptions: byte-order fields, bitfields, flag sets and tables

A bitfield of a byte and one of a word each get a getter and a setter whose contracts state the
field's number and the frame, which a caller's proof cites without reasoning about masks. A flag
set of an enum is built and queried through contracts over its model, and a table of 256 entries is
read with a byte. Each refusal below is a breach of a rule of `Meta/Layout.lean` or of the byte
index of `Meta/Check.lean`. The byte-order fields of `Lib/Bytes.lean` are tested in
`Tests/Programs/Network.lean`, since a precompiled module of this library cannot import them.

The suite has caught a seeded bug: when the clear mask of a setter in `Meta/Layout.lean` kept the
lowest bit of the field, the proof of every setter below failed.
-/


namespace MetaLayout

/-! ## Bitfields -/

/-- A control byte: an enable bit, a mode of three bits and a level of four. -/
mp bitfield Ctl : UInt8 where
  enable : 1
  mode : 3
  level : 4

example := @Ctl.getMode.spec
example := @Ctl.setMode.spec

-- setting the mode keeps the level, which the setter's frame states
mp def withMode (c : Ctl) (m : UInt64) requires m < 8
    ensures Ctl.mode result = m ∧ Ctl.level result = Ctl.level c : Ctl :=
  Ctl.setMode c m

/-- A word of three fields that cover its 64 bits. -/
mp bitfield Wide : UInt64 where
  hi : 32
  mid : 16
  lo : 16

mp def bumpLo (w : Wide) requires Wide.lo w < 65535
    ensures Wide.lo result = Wide.lo w + 1 ∧ Wide.hi result = Wide.hi w : Wide := do
  let lo := Wide.getLo w
  Wide.setLo w (lo + 1)

/-- error: the fields cover 7 bits, but the word has 8; name every bit, with a field for the bits that are reserved -/
#guard_msgs in
mp bitfield Short : UInt8 where
  a : 3
  b : 4

/-- error: a bitfield is a `UInt8` or a `UInt64` -/
#guard_msgs in
mp bitfield Odd : UInt16 where
  a : 16

/-! ## Flag sets -/

/-- The permissions of a mapping. -/
public inductive Perm where
  | read
  | write
  | exec
  deriving DecidableEq, Data

mp flags Perms : Perm

example := @Perms.insert.spec
example := @Perms.contains.spec

-- granting reading keeps every other permission
mp def grantRead (s : Perms) ensures Flags.model result Perm.read = true ∧
    Flags.model result Perm.write = Flags.model s Perm.write : Perms :=
  Perms.insert s Perm.read

-- whether a mapping can be both written and executed
mp def writeExec (s : Perms) ensures (result = true ↔
    Flags.model s Perm.write = true ∧ Flags.model s Perm.exec = true) : Bool :=
  Perms.contains s Perm.write && Perms.contains s Perm.exec

/-- An enum without `DecidableEq`. -/
public inductive Bare where
  | a
  | b
  deriving Data

/-- error: the enum of a flag set derives `DecidableEq`, which the contracts of its functions use -/
#guard_msgs in
mp flags Bares : Bare

/-! ## Tables -/

/-- The complement of each byte. -/
mp table inv : Arr UInt8 256 := Arr.ofFn fun i => (255 - i).toUInt8

example : inv[3] = 252 := by rw [inv.get 3 (by decide)]; rfl

-- a table of 256 entries is read with a byte, without an obligation
set_option mp.autoProve false in
mp def invert (b : UInt8) ensures result = 255 - b : UInt8 := do
  let t := inv.make ()
  t[b]

mp prove invert by
  intro b
  vcgen [invert]
  all_goals try simp_all [invert.Post, inv.make.Pre, inv.make.Post, inv.get]
  all_goals have := b.toNat_lt; omega

/-- error: a table has between one and 65536 entries -/
#guard_msgs in
mp table empty : Arr UInt64 0 := Arr.ofFn fun i => i.toUInt64

/-- error: the entries of a table are `UInt64` or `UInt8` -/
#guard_msgs in
mp table wrong : Arr Bool 4 := Arr.ofFn fun _ => true

-- a byte indexes only an array of at least 256 elements
/-- error: this expression has type UInt8, but usize is expected -/
#guard_msgs in
mp def small (a : Arr UInt64 4) (b : UInt8) : UInt64 := a[b]

end MetaLayout

mp unit
