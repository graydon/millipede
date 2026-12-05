module

public import Millipede.Meta.FormatGen
meta import Millipede.Meta.FormatGen
-- The static cost of a generated parser reads the bodies of the library's parsers.
import all Millipede.Format.Leaves
import all Millipede.Format.Seq
import all Millipede.Format.Code
import all Millipede.Format.Nested
import all Millipede.Format.Field

@[expose] public section

/-!
# `mp format` rejects what it cannot prove

A description that disagrees with its structure is rejected before anything is generated, and a
generator that emits wrong code (the test-only option `mp.format.seedBug`) makes the contract
proof fail, which stops the command. The seeded bugs read an integer in the wrong byte order,
swap the code of two union arms, accept a nested message whose value ends before its bytes do,
make a reader of one field skip one byte too few, compare the last byte of a constant of 16
bytes with another value, and check a parser's step bound against half the description's bound.
-/

namespace Millipede.Tests.FormatGenFail

open Millipede Millipede.Format

structure R where
  id : UInt64
  tag : UInt64
  name : LBytes 8
deriving Data

-- A width out of range.
/-- error: mp format: `uint 9` for `id`: an integer has 1 to 8 bytes -/
#guard_msgs in
mp format r1 for R := (id : uint 9 big, tag : union 1 big | 0 => (name : lbytes 1 big 8))

-- A byte string longer than its field holds.
/--
error: mp format: the field `name` of `Millipede.Tests.FormatGenFail.R` has type `LBytes 8`, but a byte string of at most 9 bytes does not fit in `LBytes 8`
-/
#guard_msgs in
mp format r2 for R := (id : uint 2 big, tag : union 1 big | 0 => (name : lbytes 1 big 9))

-- An integer read into a byte string.
/--
error: mp format: the field `name` of `Millipede.Tests.FormatGenFail.R` has type `LBytes 8`, but `uint 2` needs `UInt64`
-/
#guard_msgs in
mp format r3 for R := (id : uint 2 big, tag : union 1 big | 0 => (name : uint 2 big))

-- A field the structure does not have.
/--
error: mp format: `Millipede.Tests.FormatGenFail.R` has no field `nam` (the description reads `lbytes 1 _ 8` into it)
-/
#guard_msgs in
mp format r4 for R := (id : uint 2 big, tag : union 1 big | 0 => (nam : lbytes 1 big 8))

-- A field of the structure the description does not fill.
/-- error: mp format: the field `name` of `Millipede.Tests.FormatGenFail.R` is not in the description -/
#guard_msgs in
mp format r5 for R := (id : uint 2 big, tag : union 1 big | 0 => ())

-- An arm tag that does not fit in the tag's width.
/-- error: mp format: the arm tag 256 of `tag` does not fit in 1 byte(s) -/
#guard_msgs in
mp format r6 for R := (id : uint 2 big, tag : union 1 big | 256 => (name : lbytes 1 big 8))

-- Two arms with one tag.
/-- error: mp format: the arm tag 0 of `tag` appears twice; the second arm would never be used -/
#guard_msgs in
mp format r7 for R :=
  (id : uint 2 big, tag : union 1 big | 0 => (name : lbytes 1 big 8) | 0 => ())

-- A field filled twice on one path.
/-- error: mp format: the field `id` is filled twice on one path through the description -/
#guard_msgs in
mp format r8 for R :=
  (id : uint 2 big, tag : union 1 big | 0 => (id : uint 1 big, name : lbytes 1 big 8))

-- The seeded bug 1: the first integer is read in the other byte order.
/--
error: mp format: the proof of the parser's contract `Millipede.Tests.FormatGenFail.R.parseAt.spec` failed, so the description is not accepted (no step of the walk over the description proves this goal)
-/
#guard_msgs in
set_option mp.format.seedBug 1 in
mp format r9 for R :=
  (id : uint 2 big, tag : union 1 big | 0 => (name : lbytes 1 big 8) | 1 => ())

-- Nothing of a rejected description is left.
/-- error: Unknown constant `Millipede.Tests.FormatGenFail.R.parseAt` -/
#guard_msgs in
#check R.parseAt
/-- error: Unknown identifier `r9` -/
#guard_msgs in
#check r9

-- The seeded bug 2: each arm of the union has the code of the next arm.
/--
error: mp format: the proof of the parser's contract `Millipede.Tests.FormatGenFail.R.parseAt.spec` failed, so the description is not accepted (no step of the walk over the description proves this goal)
-/
#guard_msgs in
set_option mp.format.seedBug 2 in
mp format r10 for R :=
  (id : uint 2 big, tag : union 1 big | 0 => (name : lbytes 1 big 8) | 1 => ())

-- Without a seeded bug the same description is accepted.
mp format r11 for R :=
  (id : uint 2 big, tag : union 1 big | 0 => (name : lbytes 1 big 8) | 1 => ())

structure Inner where
  a : UInt64
  name : LBytes 4
deriving Data

mp format innerFmt for Inner := (a : uint 1 big, name : lbytes 1 big 4)

structure Outer where
  inner : Inner
deriving Data

-- A nested message whose bound does not hold every value of its structure.
/--
error: mp format: `sized 1 _ 5 Millipede.Tests.FormatGenFail.Inner` for `inner`: the bound 5 must hold every value of `Millipede.Tests.FormatGenFail.Inner`, at most 6 bytes, and fit in 1 byte(s)
-/
#guard_msgs in
mp format o1 for Outer := (inner : sized 1 big 5 Inner)

-- The seeded bug 3: a nested value that ends before the nested bytes is accepted.
/--
error: mp format: the proof of the parser's contract `Millipede.Tests.FormatGenFail.Outer.parseAt.spec` failed, so the description is not accepted (no step of the walk over the description proves this goal)
-/
#guard_msgs in
set_option mp.format.seedBug 3 in
mp format o2 for Outer := (inner : sized 1 big 6 Inner)

-- Without a seeded bug the same description is accepted.
mp format o3 for Outer := (inner : sized 1 big 6 Inner)

-- The seeded bug 4: the reader of `name` skips one byte of the two-byte id.
/--
error: mp format: the proof of the reader's contract `Millipede.Tests.FormatGenFail.R.read_name.spec` failed, so the description is not accepted (no step of the walk over the description proves this goal)
-/
#guard_msgs in
set_option mp.format.seedBug 4 in
mp format read R name

-- Without a seeded bug the same reader is accepted.
mp format read R name

structure M where
  v : UInt64
deriving Data

-- A constant has at least one byte.
/-- error: mp format: a `const` has at least one byte -/
#guard_msgs in
mp format m0 for M := (_ : const [], v : uint 1 big)

-- The seeded bug 5: the parser compares the last byte of the constant with the next value.
/--
error: mp format: the proof of the parser's contract `Millipede.Tests.FormatGenFail.M.parseAt.spec` failed, so the description is not accepted (no step of the walk over the description proves this goal)
-/
#guard_msgs in
set_option mp.format.seedBug 5 in
mp format m1 for M :=
  (_ : const [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], v : uint 1 big)

-- Without a seeded bug the same description is accepted.
mp format m2 for M :=
  (_ : const [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], v : uint 1 big)

-- The seeded bug 6: the parser's step bound is checked against half the description's bound.
/--
error: mp format steps: the static cost of `Millipede.Tests.FormatGenFail.R.parseAt` exceeds the bound that the description gives; the bound holds when each byte string and repetition has as many cells as its bound
-/
#guard_msgs in
set_option mp.format.seedBug 6 in
mp format steps R

-- Without a seeded bug the bounds hold.
mp format steps R

structure W where
  name : LBytes 8
deriving Data

mp format w1 for W := (name : lbytes 1 big 4)

-- A byte string with more cells than its bound: the loops of the code run over the cells, so the
-- description's bound does not hold.
/--
error: mp format steps: the static cost of `Millipede.Tests.FormatGenFail.W.parseAt` exceeds the bound that the description gives; the bound holds when each byte string and repetition has as many cells as its bound
-/
#guard_msgs in
mp format steps W

end Millipede.Tests.FormatGenFail
