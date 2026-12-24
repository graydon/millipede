module

/-!
# Core types

The types of Millipede's Core term language. A Core type says how a value is laid out in memory
and whether it is linear, which means that it must be used exactly once on every path through a
function. The layout itself is computed in `Millipede.Core.Layout`.
-/

namespace Millipede.Core

/-- A scalar type, whose values fit in one machine word. -/
public inductive Scalar where
  /-- the unsigned 64-bit word `UInt64` -/
  | u64
  /-- the unsigned byte `UInt8` -/
  | u8
  /-- `Bool`, held as the byte 0 or 1 -/
  | bool
  /-- `usize`, a size, length, index or offset, held in a word of the target's width -/
  | usize
  /-- the signed 64-bit word `Int64`, held as its two's-complement bit pattern -/
  | i64
  /-- the unsigned 32-bit integer `UInt32` -/
  | u32
  /-- the signed 32-bit integer `Int32`, held as its two's-complement bit pattern -/
  | i32
  deriving @[expose] DecidableEq, Repr, Inhabited

mutual
/-- A Core type. Structures and enums are structural: a structure is its list of fields and an
enum is its list of constructor payloads, so two declarations with the same shape have the same
Core type. References and slices appear only as the types of parameters and `let` bindings,
which the checks enforce. -/
public inductive Ty where
    /-- `Unit`, which takes no space -/
  | unit
    /-- a scalar -/
  | scalar (s : Scalar)
    /-- a fixed-size array `Arr elem len` -/
  | arr (elem : Ty) (len : Nat)
    /-- a structure, or a pair, with its fields in declaration order; `linear` marks a structure
  declared linear even when no field is -/
  | struct (fields : TyList) (linear : Bool)
    /-- an enum, laid out as a tag word followed by the payload of its constructor; a
  constructor without a field has payload `unit` -/
  | enum (payloads : TyList) (linear : Bool)
    /-- a shared (`exclusive := false`) or exclusive (`exclusive := true`) reference to a place -/
  | ref (exclusive : Bool) (target : Ty)
    /-- a shared or exclusive slice of consecutive elements, passed as a pointer and a length -/
  | slice (exclusive : Bool) (elem : Ty)
    /-- `Slots elem n`, a row of `n` cells, each of which is empty or full -/
  | slots (elem : Ty) (len : Nat)
/-- A list of Core types, the fields of a structure or the payloads of an enum. -/
public inductive TyList where
  | nil
  | cons (head : Ty) (tail : TyList)
end

public instance : Inhabited Ty :=
  ⟨.unit⟩

deriving instance @[expose] DecidableEq for Ty

deriving instance Repr for Ty

namespace Ty

/-- `UInt64` -/
public abbrev u64 : Ty :=
  .scalar .u64

/-- `UInt8` -/
public abbrev u8 : Ty :=
  .scalar .u8

/-- `Bool` -/
public abbrev bool : Ty :=
  .scalar .bool

/-- `usize` -/
public abbrev usize : Ty :=
  .scalar .usize

/-- `Int64` -/
public abbrev i64 : Ty :=
  .scalar .i64

/-- `UInt32` -/
public abbrev u32 : Ty :=
  .scalar .u32

/-- `Int32` -/
public abbrev i32 : Ty :=
  .scalar .i32

/-- A pair `A × B`, which is a structure of two fields. -/
public abbrev pair (a b : Ty) : Ty :=
  .struct (.cons a (.cons b .nil)) false

/-- `Result ε α`, the linear enum whose constructor 0 is `ok a` and constructor 1 is `err e`. -/
public abbrev result (err ok : Ty) : Ty :=
  .enum (.cons ok (.cons err .nil)) true

end Ty

/-- Convert a Lean list of types to a `TyList`. -/
@[expose] public def TyList.ofList : List Ty → TyList
  | [] => .nil
  | t :: ts => .cons t (TyList.ofList ts)

/-- Convert a `TyList` to a Lean list of types. -/
@[expose] public def TyList.toList : TyList → List Ty
  | .nil => []
  | .cons t ts => t :: ts.toList

/-- The `k`th type of a `TyList`, if there is one. -/
@[expose] public def TyList.get? : TyList → Nat → Option Ty
  | .nil, _ => none
  | .cons t _, 0 => some t
  | .cons _ ts, k + 1 => ts.get? k

mutual
/-- A type is linear when it is `Result`, a declared-linear structure or enum, or has a linear
part. A linear value must be used exactly once on every path. -/
@[expose] public def Ty.isLinear : Ty → Bool
  | .unit | .scalar _ | .ref _ _ | .slice _ _ => false
  | .arr elem _ => elem.isLinear
  | .slots elem _ => elem.isLinear
  | .struct fields linear => linear || fields.anyLinear
  | .enum payloads linear => linear || payloads.anyLinear
/-- Whether any type of the list is linear. -/
@[expose] public def TyList.anyLinear : TyList → Bool
  | .nil => false
  | .cons t ts => t.isLinear || ts.anyLinear
end

end Millipede.Core
