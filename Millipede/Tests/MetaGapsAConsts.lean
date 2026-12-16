module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
open Millipede

/-!
# Shared constants and structures for cross-module tests

This module exports character literals, sizes, natural number constants, structures and helper
functions used by `MetaGapsA` to verify cross-module constant folding, conversions and array
field slicing.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Tests.MetaGapsAConsts

/-- The `'#'` character as a 64-bit unsigned word. -/
public abbrev tagU64 : UInt64 := '#'

/-- The `'#'` character as an unsigned byte. -/
public abbrev tagU8 : UInt8 := '#'

/-- The `'#'` character as a 32-bit unsigned word. -/
public abbrev tagU32 : UInt32 := '#'

/-- The `'#'` character as a 64-bit signed word. -/
public abbrev tagI64 : Int64 := '#'

/-- The `'#'` character as a 32-bit signed word. -/
public abbrev tagI32 : Int32 := '#'

/-- The ASCII code of `'#'` as a natural number. -/
public abbrev tagNat : Nat := '#'

/-- A cross-module size constant used in constant arithmetic and checked operations. -/
public abbrev flushEvery : usize := 8

/-- A cross-module natural number count fitting in 32 bits. -/
public abbrev blockLen : Nat := 1024

/-- A cross-module natural number exceeding 32 bits for 64-bit conversions. -/
public abbrev bigShift : Nat := 1 <<< 40

/-- A cross-module natural number fitting in a byte. -/
public abbrev smallByte : Nat := 200

/-- The largest 32-bit unsigned value as a natural number. -/
public abbrev maxU32Nat : Nat := 4294967295

namespace Inner

/-- A nested namespace constant length. -/
public abbrev innerLen : Nat := 64

/-- A nested namespace character literal word. -/
public abbrev innerTag : UInt64 := '!'

end Inner

/-- A pair of 64-bit unsigned coordinates. -/
public structure Point where
  /-- the horizontal coordinate -/
  x : UInt64
  /-- the vertical coordinate -/
  y : UInt64
  deriving Data

/-- A nested record holding an array and a tag. -/
public structure InnerRec where
  /-- the inner element array -/
  arr : Arr UInt64 4
  /-- a tag word -/
  tag : UInt64
  deriving Data

/-- A container structure with top-level and nested arrays. -/
public structure Buf where
  /-- a header word preserved by field updates -/
  head : UInt64
  /-- the primary buffer array -/
  data : Arr UInt64 6
  /-- a nested structure holding another array -/
  inner : InnerRec
  deriving Data

mp def exportedTailIdx : usize := flushEvery - 1

mp def exportedCheckedStep (x : UInt64) : Result Unit UInt64 := x -? 1

mp def writeSecond (s : &mut [UInt64])
    requires 2 ≤ s.len
    ensures s'.toList[1]? = some 99 : Unit := do
  s[1] := 99

/-- info: every theorem of this module's functions is proved -/
#guard_msgs in
#mp_open

end Millipede.Tests.MetaGapsAConsts
