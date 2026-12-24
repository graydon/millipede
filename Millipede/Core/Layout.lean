module

public import Millipede.Core.Value
public import Millipede.Core.Memory

/-!
# Layout

The size, alignment and field offsets of every Core type, and the bytes that hold a value of
it in memory. The layout is the one a C compiler for x86-64 System V gives the corresponding C
type, so a structure's fields lie in order, each at the next offset that is a multiple of its
alignment, and its size is rounded up to its alignment. A `Bool` and a `UInt8` take one byte, a
`UInt64` eight, and a `usize`, a reference or a slice's pointer and length one word each.

An enum is laid out as a structure whose first field is a tag word and whose second field is
the union of the payloads, so the payload starts at the first offset after the tag word that
suits every payload. A cell of `Slots elem n` is laid out as the enum whose constructor 0 is the
empty cell and constructor 1 holds an `elem`.

`Ty.encode` gives the bytes of a value, with every padding byte zero, and `Ty.decode` reads a
value back from them. An enum value whose tag does not fit in the tag word has no encoding.
`Millipede.Core.Layout.roundTrip` in `Millipede.Core.LayoutProofs` proves that an encoding takes
exactly the type's size and decodes back to the value.
-/

namespace Millipede.Core

/-- The size and alignment of a type in bytes. This is data the compiler computes with. -/
public structure Shape where
  /-- the size in bytes, a multiple of the alignment -/
  size : Nat
  /-- the alignment in bytes, at least 1 -/
  align : Nat
  deriving @[expose] DecidableEq, Repr, Inhabited

namespace Layout

/-- The least multiple of `align` that is at least `n`, for `align` at least 1. -/
@[expose] public def roundUp (n align : Nat) : Nat :=
  (n + align - 1) / align * align

/-- The largest alignment of a list of shapes, and 1 for none. -/
@[expose] public def maxAlign : List Shape → Nat
  | [] => 1
  | s :: ss => max s.align (maxAlign ss)

/-- The largest size of a list of shapes, and 0 for none. -/
@[expose] public def maxSize : List Shape → Nat
  | [] => 0
  | s :: ss => max s.size (maxSize ss)

/-- The offsets of a structure's fields when the first may start at `offset`. -/
@[expose] public def fieldOffsets : List Shape → Nat → List Nat
  | [], _ => []
  | s :: ss, offset => roundUp offset s.align :: fieldOffsets ss (roundUp offset s.align + s.size)

/-- The offset just after a structure's last field when the first may start at `offset`. -/
@[expose] public def fieldsEnd : List Shape → Nat → Nat
  | [], offset => offset
  | s :: ss, offset => fieldsEnd ss (roundUp offset s.align + s.size)

/-- The shape of a structure with fields of these shapes. -/
@[expose] public def structShape (fields : List Shape) : Shape :=
  { size := roundUp (fieldsEnd fields 0) (maxAlign fields), align := maxAlign fields }

/-- The offset of an enum's payload: the first offset after the tag word that suits every
payload. -/
@[expose] public def payloadOffset (width : Width) (payloads : List Shape) : Nat :=
  roundUp width.bytes (maxAlign payloads)

/-- The shape of an enum with payloads of these shapes: a tag word, then the largest payload. -/
@[expose] public def enumShape (width : Width) (payloads : List Shape) : Shape :=
  let align := max width.bytes (maxAlign payloads)
  { size := roundUp (payloadOffset width payloads + maxSize payloads) align, align }

end Layout

/-- The number of bytes of a scalar type. -/
@[expose] public def Scalar.bytes (width : Width) : Scalar → Nat
  | .u64 => 8
  | .u8 => 1
  | .bool => 1
  | .usize => width.bytes
  | .i64 => 8
  | .u32 | .i32 => 4

/-- The shapes of the two constructors of a `Slots` cell: empty, and full with an element of
shape `elem`. -/
@[expose] public def Layout.slotPayloads (elem : Shape) : List Shape :=
  [⟨0, 1⟩, elem]

mutual
/-- The size and alignment of a type. -/
@[expose] public def Ty.shape (width : Width) : Ty → Shape
  | .unit => ⟨0, 1⟩
  | .scalar s => ⟨s.bytes width, s.bytes width⟩
  | .arr elem len => ⟨len * (elem.shape width).size, (elem.shape width).align⟩
  | .struct fields _ => Layout.structShape (fields.shapes width)
  | .enum payloads _ => Layout.enumShape width (payloads.shapes width)
  | .ref _ _ => ⟨width.bytes, width.bytes⟩
  | .slice _ _ => ⟨2 * width.bytes, width.bytes⟩
  | .slots elem len =>
    let cell := Layout.enumShape width (Layout.slotPayloads (elem.shape width))
    ⟨len * cell.size, cell.align⟩
/-- The shapes of a list of types. -/
@[expose] public def TyList.shapes (width : Width) : TyList → List Shape
  | .nil => []
  | .cons t ts => t.shape width :: ts.shapes width
end

/-- The size of a type in bytes. -/
public abbrev Ty.size (width : Width) (ty : Ty) : Nat :=
  (ty.shape width).size

/-- The alignment of a type in bytes. -/
public abbrev Ty.align (width : Width) (ty : Ty) : Nat :=
  (ty.shape width).align

/-- The offsets of a structure's fields from the start of the structure. -/
@[expose] public def TyList.fieldOffsets (width : Width) (fields : TyList) : List Nat :=
  Layout.fieldOffsets (fields.shapes width) 0

namespace Layout

/-- `count` zero bytes, the value of padding. -/
@[expose] public def zeros (count : Nat) : List UInt8 :=
  List.replicate count 0

/-- The number held little-endian in a list of bytes. -/
@[expose] public def bytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesToNat bs

/-- The `count` bytes of a list from `start`. -/
@[expose] public def window (bytes : List UInt8) (start count : Nat) : List UInt8 :=
  (bytes.drop start).take count

/-- The bytes of an enum value whose constructor is `tag` and whose payload has the bytes
`payload`, for an enum with payloads of these shapes: the tag word, zero padding, the payload,
and zero padding to the enum's size. -/
@[expose] public def enumBytes (width : Width) (payloads : List Shape) (tag : Nat) (payload : List UInt8) :
    List UInt8 :=
  let offset := payloadOffset width payloads
  let size := (enumShape width payloads).size
  Memory.natBytes tag width.bytes ++ zeros (offset - width.bytes) ++ payload ++
    zeros (size - offset - payload.length)

/-- The bytes of a `Slots` cell, given the encoding of its element type. -/
@[expose] public def slotCellBytes (width : Width) (elem : Shape) (encodeElem : Val → Option (List UInt8)) :
    Val → Option (List UInt8)
  | .enum 0 .unit => some (enumBytes width (slotPayloads elem) 0 [])
  | .enum 1 v => (encodeElem v).map (enumBytes width (slotPayloads elem) 1)
  | _ => none

/-- Read a `Slots` cell from its bytes, given the decoding of its element type. -/
@[expose] public def slotCellOfBytes (width : Width) (elem : Shape) (decodeElem : List UInt8 → Option Val)
    (bytes : List UInt8) : Option Val :=
  match bytesToNat (bytes.take width.bytes) with
  | 0 => some (.enum 0 .unit)
  | 1 => (decodeElem (bytes.drop (payloadOffset width (slotPayloads elem)))).map (.enum 1)
  | _ => none

end Layout

mutual
/-- The bytes of a value of a type, with padding zero, or `none` when the value is not of the
type, when the type has no value in memory, which is so for references and slices, or when an
enum tag does not fit in the tag word. -/
@[expose] public def Ty.encode (width : Width) : Ty → Val → Option (List UInt8)
  | .unit, v =>
    match v with
    | .unit => some []
    | _ => none
  | .scalar s, v =>
    match v with
    | .scalar s' n =>
      if s = s' ∧ n < s.size width then some (Memory.natBytes n (s.bytes width)) else none
    | _ => none
  | .arr elem len, v =>
    match v with
    | .agg elems =>
      if elems.length = len then (elems.mapM (elem.encode width)).map List.flatten else none
    | _ => none
  | .struct fields _, v =>
    match v with
    | .agg elems =>
      (fields.encodeFields width elems 0).map fun bytes =>
        bytes ++ Layout.zeros ((Layout.structShape (fields.shapes width)).size - bytes.length)
    | _ => none
  | .enum payloads _, v =>
    match v with
    | .enum tag payload =>
      if tag < 2 ^ width.bits then
        (payloads.encodeAt width tag payload).map
          (Layout.enumBytes width (payloads.shapes width) tag)
      else none
    | _ => none
  | .ref _ _, _ => none
  | .slice _ _, _ => none
  | .slots elem len, v =>
    match v with
    | .agg cells =>
      if cells.length = len then
        (cells.mapM (Layout.slotCellBytes width (elem.shape width) (elem.encode width))).map
          List.flatten
      else none
    | _ => none
/-- The bytes of a structure's fields from `offset`, each preceded by the zero padding that
aligns it, or `none` when the values are not the fields' types. -/
@[expose] public def TyList.encodeFields (width : Width) : TyList → List Val → Nat → Option (List UInt8)
  | .nil, vs, _ =>
    match vs with
    | [] => some []
    | _ :: _ => none
  | .cons t ts, vs, offset =>
    match vs with
    | v :: rest =>
      let start := Layout.roundUp offset (t.align width)
      match t.encode width v, ts.encodeFields width rest (start + t.size width) with
      | some here, some later => some (Layout.zeros (start - offset) ++ here ++ later)
      | _, _ => none
    | [] => none
/-- The bytes of the payload of constructor `tag`, or `none` when there is no such constructor
or the payload is not of its type. -/
@[expose] public def TyList.encodeAt (width : Width) : TyList → Nat → Val → Option (List UInt8)
  | .nil, _, _ => none
  | .cons t ts, tag, v =>
    match tag with
    | 0 => t.encode width v
    | k + 1 => ts.encodeAt width k v
end

mutual
/-- Read a value of a type from the bytes that hold it, ignoring padding, or `none` when the
bytes hold no value of the type. -/
@[expose] public def Ty.decode (width : Width) : Ty → List UInt8 → Option Val
  | .unit, _ => some .unit
  | .scalar s, bytes =>
    let n := Layout.bytesToNat (bytes.take (s.bytes width))
    if n < s.size width then some (.scalar s n) else none
  | .arr elem len, bytes =>
    let stride := elem.size width
    ((List.range len).mapM fun i => elem.decode width (Layout.window bytes (i * stride) stride)).map
      .agg
  | .struct fields _, bytes => (fields.decodeFields width bytes 0).map .agg
  | .enum payloads _, bytes =>
    let tag := Layout.bytesToNat (bytes.take width.bytes)
    let offset := Layout.payloadOffset width (payloads.shapes width)
    (payloads.decodeAt width tag (bytes.drop offset)).map (.enum tag)
  | .ref _ _, _ => none
  | .slice _ _, _ => none
  | .slots elem len, bytes =>
    let cell := Layout.enumShape width (Layout.slotPayloads (elem.shape width))
    ((List.range len).mapM fun i =>
          Layout.slotCellOfBytes width (elem.shape width) (elem.decode width)
            (Layout.window bytes (i * cell.size) cell.size)).map
      .agg
/-- Read a structure's fields from the bytes of the structure, the first field's padding
starting at `offset`. -/
@[expose] public def TyList.decodeFields (width : Width) : TyList → List UInt8 → Nat → Option (List Val)
  | .nil, _, _ => some []
  | .cons t ts, bytes, offset =>
    let start := Layout.roundUp offset (t.align width)
    match t.decode width (Layout.window bytes start (t.size width)),
      ts.decodeFields width bytes (start + t.size width) with
    | some here, some later => some (here :: later)
    | _, _ => none
/-- Read the payload of constructor `tag` from the bytes that start at the payload. -/
@[expose] public def TyList.decodeAt (width : Width) : TyList → Nat → List UInt8 → Option Val
  | .nil, _, _ => none
  | .cons t ts, tag, bytes =>
    match tag with
    | 0 => t.decode width (bytes.take (t.size width))
    | k + 1 => ts.decodeAt width k bytes
end

end Millipede.Core
