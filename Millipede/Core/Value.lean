module

public import Millipede.Core.Syntax

/-!
# Source values

The values that the meaning of a Core term computes with. A scalar is a natural number tagged
with its scalar type, so a proof about a program reads a word as the number it stands for, and
the number is below the size of the type in every value the semantics builds. A `Bool` is the
number 0 or 1, as in an `Atom.lit`.

A structure or array is the list of its fields or elements, and an enum value is a constructor
tag with its payload. A reference is a path into the store of the function that runs, which
names a cell and the fields and elements to select inside it, and a slice is a path to an array
with a start and a length.

The width of a word is a parameter of the semantics, which reaches it as a `Width`. Only the
type `usize` and the size of references depend on it, because a `UInt64` is 64 bits on every
target.
-/

namespace Millipede.Core

/-- The width of a machine word on a target, which fixes `Word.max`, the largest `usize`. This is
a mix: `bits` is data, and `valid` is the proof that a target's word is 32 or 64 bits wide. -/
public structure Width where
  /-- the number of bits in a word -/
  bits : Nat
  /-- a word is 32 or 64 bits wide -/
  valid : bits = 32 ∨ bits = 64

/-- The width of a word on a 64-bit target, the only target built. -/
@[expose] public def Width.w64 : Width :=
  ⟨64, .inr rfl⟩

/-- The width of a word on a 32-bit target. -/
@[expose] public def Width.w32 : Width :=
  ⟨32, .inl rfl⟩

/-- `Word.max`, the largest size of the target, `2^bits - 1`. -/
@[expose] public def Width.max (width : Width) : Nat :=
  2 ^ width.bits - 1

/-- The number of bytes in a word. -/
@[expose] public def Width.bytes (width : Width) : Nat :=
  width.bits / 8

/-- The number of values of a scalar type: a value of the type is below this number. -/
@[expose] public def Scalar.size (width : Width) : Scalar → Nat
  | .u64 => 2 ^ 64
  | .u8 => 256
  | .bool => 2
  | .usize => 2 ^ width.bits
  | .i64 => 2 ^ 64
  | .u32 | .i32 => 2 ^ 32

/-- The number of bits a scalar type is shifted within: 64 for a `UInt64`, 8 for a byte. A
`Bool` and a `usize` take no shifts, so their shift width is 0. -/
@[expose] public def Scalar.shiftBits : Scalar → Nat
  | .u64 | .i64 => 64
  | .u32 | .i32 => 32
  | .u8 => 8
  | .bool | .usize => 0

/-- Whether a scalar type is signed, so that its number is the two's-complement pattern of an
integer that may be negative. -/
@[expose] public def Scalar.signed : Scalar → Bool
  | .i64 | .i32 => true
  | _ => false

/-- The integer that the number `n` of a scalar of type `ty` stands for: the number itself for an
unsigned type, and for a signed type the number less the type's size when its top bit is set. -/
@[expose] public def Scalar.toInt (width : Width) (ty : Scalar) (n : Nat) : Int :=
  if ty.signed && decide (ty.size width ≤ 2 * n) then (n : Int) - ty.size width else n

/-- The smallest integer of a scalar type: 0, or minus half the size for a signed type. -/
@[expose] public def Scalar.minInt (width : Width) (ty : Scalar) : Int :=
  if ty.signed then -((ty.size width / 2 : Nat) : Int) else 0

/-- The largest integer of a scalar type: one less than the size, or than half the size for a
signed type. -/
@[expose] public def Scalar.maxInt (width : Width) (ty : Scalar) : Int :=
  if ty.signed then ((ty.size width / 2 : Nat) : Int) - 1 else (ty.size width : Int) - 1

/-- The number that holds an integer in a scalar type: the integer modulo the type's size, which
for a signed type is its two's-complement pattern. -/
@[expose] public def Scalar.ofInt (width : Width) (ty : Scalar) (i : Int) : Nat :=
  (i % (ty.size width : Int)).toNat

/-- The canonical word that holds the number `n` of a scalar of type `ty` in a register: the
number itself, except for an `Int32`, whose word is sign-extended, so a negative `Int32` has the
bits above its 32 set, as C and the RISC-V convention keep an `int`. -/
@[expose] public def Scalar.word (width : Width) : Scalar → Nat → Nat
  | .i32, n => if n < 2147483648 then n else n + (2 ^ width.bits - 2 ^ 32)
  | _, n => n

/-- A path into a store: the absolute level of a cell, counted from the oldest cell, and the
fields and elements selected inside the cell's value. A reference holds a path, and because a
reference never outlives the block that created it, the cell it names stays at its level. -/
public structure Path where
  /-- the level of the cell, 0 for the oldest cell of the store -/
  root : Nat
  /-- the field and element numbers to select, outermost first -/
  sel : List Nat
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- A source value. -/
public inductive Val where
  /-- the unit value `()` -/
  | unit
  /-- a scalar of type `ty` whose value is the number `value` -/
  | scalar (ty : Scalar) (value : Nat)
  /-- a structure, an array or a `Slots` row, given by its fields, elements or cells in order -/
  | agg (elems : List Val)
  /-- an enum value: the tag of its constructor and its payload, `unit` when it has none -/
  | enum (tag : Nat) (payload : Val)
  /-- a shared or exclusive reference to the place at a path -/
  | ref (target : Path)
  /-- a slice of `len` consecutive elements, from element `start`, of the array at a path -/
  | slice (array : Path) (start len : Nat)
  deriving Repr, Inhabited

mutual
/-- Decide whether two values are equal, by structural recursion so that the kernel can run
it. -/
@[expose] public def Val.decEq : (a b : Val) → Decidable (a = b)
  | .unit, .unit => isTrue rfl
  | .scalar ty value, .scalar ty' value' =>
    if h : ty = ty' ∧ value = value' then isTrue (by rw [h.1, h.2])
    else
      isFalse
        (by
          intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .agg elems, .agg elems' =>
    match Val.decEqList elems elems' with
    | isTrue h => isTrue (by rw [h])
    | isFalse h =>
      isFalse
        (by
          intro e; cases e; exact h rfl)
  | .enum tag payload, .enum tag' payload' =>
    if ht : tag = tag' then
      match Val.decEq payload payload' with
      | isTrue h => isTrue (by rw [ht, h])
      | isFalse h =>
        isFalse
          (by
            intro e; cases e; exact h rfl)
    else
      isFalse
        (by
          intro e; cases e; exact ht rfl)
  | .ref target, .ref target' =>
    if h : target = target' then isTrue (by rw [h])
    else
      isFalse
        (by
          intro e; cases e; exact h rfl)
  | .slice array start len, .slice array' start' len' =>
    if h : array = array' ∧ start = start' ∧ len = len' then isTrue (by rw [h.1, h.2.1, h.2.2])
    else
      isFalse
        (by
          intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .unit, .scalar .. | .unit, .agg _ | .unit, .enum .. | .unit, .ref _ | .unit, .slice .. |
    .scalar .., .unit | .scalar .., .agg _ | .scalar .., .enum .. | .scalar .., .ref _ | .scalar ..,
    .slice .. | .agg _, .unit | .agg _, .scalar .. | .agg _, .enum .. | .agg _, .ref _ | .agg _,
    .slice .. | .enum .., .unit | .enum .., .scalar .. | .enum .., .agg _ | .enum .., .ref _ |
    .enum .., .slice .. | .ref _, .unit | .ref _, .scalar .. | .ref _, .agg _ | .ref _, .enum .. |
    .ref _, .slice .. | .slice .., .unit | .slice .., .scalar .. | .slice .., .agg _ | .slice ..,
    .enum .. | .slice .., .ref _ =>
    isFalse
      (by
        intro e; cases e)
/-- Decide whether two lists of values are equal. -/
@[expose] public def Val.decEqList : (a b : List Val) → Decidable (a = b)
  | [], [] => isTrue rfl
  | v :: vs, v' :: vs' =>
    match Val.decEq v v', Val.decEqList vs vs' with
    | isTrue h, isTrue hs => isTrue (by rw [h, hs])
    | isFalse h, _ =>
      isFalse
        (by
          intro e; cases e; exact h rfl)
    | _, isFalse hs =>
      isFalse
        (by
          intro e; cases e; exact hs rfl)
  | [], _ :: _ | _ :: _, [] =>
    isFalse
      (by
        intro e; cases e)
end

public instance : DecidableEq Val :=
  Val.decEq

namespace Val

/-- A `UInt64` value. -/
public abbrev u64 (n : Nat) : Val :=
  .scalar .u64 n

/-- A `UInt8` value. -/
public abbrev u8 (n : Nat) : Val :=
  .scalar .u8 n

/-- A `usize` value. -/
public abbrev usize (n : Nat) : Val :=
  .scalar .usize n

/-- An `Int64` value, given by its two's-complement pattern. -/
public abbrev i64 (n : Nat) : Val :=
  .scalar .i64 n

/-- A `Bool` value, which is 1 for `true` and 0 for `false`. -/
public abbrev bool (b : Bool) : Val :=
  .scalar .bool (if b then 1 else 0)

/-- The `Result` value `ok v`, constructor 0 of `Ty.result`. -/
public abbrev ok (v : Val) : Val :=
  .enum 0 v

/-- The `Result` value `err e`, constructor 1 of `Ty.result`. -/
public abbrev err (e : Val) : Val :=
  .enum 1 e

/-- The part of a value selected by a list of field and element numbers, if there is one. -/
@[expose] public def get : Val → List Nat → Option Val
  | v, [] => some v
  | .agg elems, k :: rest =>
    match elems[k]? with
    | some elem => elem.get rest
    | none => none
  | _, _ :: _ => none

/-- The value with the part selected by a list of field and element numbers replaced, if that
part exists. -/
@[expose] public def set : Val → List Nat → Val → Option Val
  | _, [], new => some new
  | .agg elems, k :: rest, new =>
    match elems[k]? with
    | some elem =>
      match elem.set rest new with
      | some elem' => some (.agg (elems.set k elem'))
      | none => none
    | none => none
  | _, _ :: _, _ => none

/-- Selecting a path in two parts selects the second part in the value the first selects. -/
public theorem get_append : ∀ (v : Val) (a b : List Nat), v.get (a ++ b) = (v.get a).bind (·.get b)
  | v, [], b => by simp [Val.get]
  | v, k :: rest, b => by
    cases v <;> simp only [List.cons_append, Val.get] <;> (try split) <;> simp [get_append]

end Val

/-- Whether a value is a cell of `Slots elem n`: an empty cell is `enum 0 unit` and a full cell is
`enum 1 v` with `v` of the element type, which `admitsElem` decides. -/
@[expose] public def Val.isSlotCell (admitsElem : Val → Bool) : Val → Bool
  | .enum 0 .unit => true
  | .enum 1 v => admitsElem v
  | _ => false

mutual
/-- Whether a value is a value of a type. A reference or slice admits every path, because
whether the path names a place of the right type is a fact about the store. -/
@[expose] public def Ty.admits (width : Width) : Ty → Val → Bool
  | .unit, v => v == .unit
  | .scalar s, v =>
    match v with
    | .scalar s' n => s == s' && decide (n < s.size width)
    | _ => false
  | .arr elem len, v =>
    match v with
    | .agg elems => elems.length == len && elems.all (elem.admits width)
    | _ => false
  | .struct fields _, v =>
    match v with
    | .agg elems => fields.admitsAll width elems
    | _ => false
  | .enum payloads _, v =>
    match v with
    | .enum tag payload => payloads.admitsAt width tag payload
    | _ => false
  | .ref _ _, v =>
    match v with
    | .ref _ => true
    | _ => false
  | .slice _ _, v =>
    match v with
    | .slice .. => true
    | _ => false
  | .slots elem len, v =>
    match v with
    | .agg cells => cells.length == len && cells.all (Val.isSlotCell (elem.admits width))
    | _ => false
/-- Whether a list of values are the fields of a structure, one for each type of the list. -/
@[expose] public def TyList.admitsAll (width : Width) : TyList → List Val → Bool
  | .nil, vs => vs.isEmpty
  | .cons t ts, vs =>
    match vs with
    | v :: rest => t.admits width v && ts.admitsAll width rest
    | [] => false
/-- Whether a value is the payload of constructor `tag` of an enum with these payload types. -/
@[expose] public def TyList.admitsAt (width : Width) : TyList → Nat → Val → Bool
  | .nil, _, _ => false
  | .cons t ts, tag, v =>
    match tag with
    | 0 => t.admits width v
    | k + 1 => ts.admitsAt width k v
end

/-- A scalar type admits a scalar value of that type below the type's size. -/
public theorem Ty.admits_scalar (width : Width) (s : Scalar) (n : Nat) :
    Ty.admits width (.scalar s) (.scalar s n) = decide (n < s.size width) := by simp [Ty.admits]

end Millipede.Core
