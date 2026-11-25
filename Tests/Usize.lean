module

public import Millipede.Meta.MpDef
public import Tests.A64Select
meta import Millipede.Meta.MpDef
meta import Tests.A64Select

@[expose] public section

/-!
# Tests for sizes

A `usize` is a size, length, index or offset, held in a 64-bit word. It has the checked `+ - *`,
`/` and `%` and the comparisons, and it converts to and from words and bytes with `.toUInt64`,
`.toUInt8` and `.toUsize`. This suite elaborates functions over sizes, runs them in Lean and on
both machine models, and checks that each run agrees with the Lean function. It shows that the
obligations of size arithmetic are real, since a sum of arbitrary sizes has no `f.safe`, and that
the operations a size does not have are refused. A copy of a function elaborated with the seeded
bug `size-sub-swap`, which swaps the operands of `-` on sizes, computes a different value, which
the runs catch.
-/

namespace Millipede.Tests.Usize

open Millipede Millipede.Tests.Core Millipede.Tests.Select Millipede.Tests.A64Select

/-! ## Arithmetic, comparisons and conversions -/

/-- The midpoint of a range, whose obligations follow from `lo ≤ hi`. -/
mp def mid (lo hi : usize) requires lo ≤ hi : usize := lo + (hi - lo) / 2

/-- The area of a rectangle, whose product fits by `requires`. -/
mp def area (w h : usize) requires w < 1000 ∧ h < 1000 : usize := w * h % 7 + 1

/-- A code for the order of two sizes. -/
mp def order (a b : usize) : UInt64 :=
  let x := if a < b then 1 else 0
  let y := if a ≤ b then 2 else 0
  let z := if a == b then 4 else 0
  let u := if a != b then 8 else 0
  let v := if a > b then 16 else 0
  let w := if a ≥ b then 32 else 0
  x +% y +% z +% u +% v +% w

/-- Conversions between sizes, words and bytes. -/
mp def conv (x : UInt64) (b : UInt8) requires x < 1000 : UInt64 :=
  let s := x.toUsize + b.toUsize
  ((s % 256).toUInt8.toUsize + s).toUInt64

/-- The sum `0 + 1 + … + 9` over a range of sizes, and the same with a lower bound of 3. -/
mp def sumRange : usize := do
  let mut acc : usize := 0
  for i in (0 : usize)...<10 do
    acc := acc + i
  acc

mp def sumFrom3 : usize := do
  let mut acc : usize := 0
  for i in (3 : usize)...<10 do
    acc := acc + i
  acc

-- A function with `requires` returns its result paired with `()`.
example : (mid 4 10).run.1 = 7 := by decide
example : (area 30 40).run.1 = 4 := by decide
example : (order 3 5).run = 1 + 2 + 8 := by decide
example : (order 5 5).run = 2 + 4 + 32 := by decide
example : (order 7 5).run = 8 + 16 + 32 := by decide
example : (conv 300 20).run.1 = 64 + 320 := by decide
example : sumRange.run = 45 := by decide
example : sumFrom3.run = 42 := by decide

-- The automatic attempt discharges every obligation.
example := @mid.safe
example := @area.safe
example := @order.safe
example := @conv.safe
example := @sumRange.safe
example := @sumFrom3.safe

/-! ## Runs on both machines

Each function runs on the x64 and arm64 models, and its result bytes are the encoding of the
Lean function's value. The environment lists the arguments last first. -/

/-- The x64 and arm64 runs give the encoding of `v`. -/
def runsGive {Γ : List Ty} {t : Ty} (e : Exp Γ t) (env : Env Γ) (v : t.carrier) : Bool :=
  (x64Run 5 ω0 e env 100000).map (·.1) == some (Data.encodeBytes v) &&
    (a64Run ω0 e env 100000).map (·.1) == some (Data.encodeBytes v)

#guard runsGive mid.exp (.cons (10 : Word) (.cons (4 : Word) .nil)) ((7 : Word), ())
#guard runsGive area.exp (.cons (40 : Word) (.cons (30 : Word) .nil)) ((4 : Word), ())
#guard runsGive order.exp (.cons (5 : Word) (.cons (3 : Word) .nil)) (11 : UInt64)
#guard runsGive order.exp (.cons (5 : Word) (.cons (7 : Word) .nil)) (56 : UInt64)
#guard runsGive conv.exp (.cons (20 : UInt8) (.cons (300 : UInt64) .nil)) ((384 : UInt64), ())
#guard runsGive sumRange.exp .nil (45 : Word)
#guard runsGive sumFrom3.exp .nil (42 : Word)
-- A wrong expectation fails.
#guard !runsGive mid.exp (.cons (10 : Word) (.cons (4 : Word) .nil)) ((6 : Word), ())

/-! ## Obligations -/

-- `a + b` on arbitrary sizes may overflow, so `addO.safe` is missing.
/-- info: the obligations of `addO` were not discharged automatically; prove them with `mp prove addO.safe := …` (the goal is `addO.SafeGoal`); left:
a : Word
b : Word
⊢ a.toNat + b.toNat < 18446744073709551616 -/
#guard_msgs in
mp def addO (a b : usize) : usize := a + b

/-- The obligation is exactly that the sum fits. -/
example (ω : Oracle) (w : World) (a b : Word) :
    addO.exp.safe ω (.cons b (.cons a .nil)) w ↔ a.toNat + b.toNat < 2 ^ 64 := by
  simp [addO.exp, Exp.safe, Prim.ok, Args.denote, Atom.denote]

set_option mp.autoSafe false in
mp def subO (a b : usize) : usize := a - b

/-- A difference below zero refutes the obligation of `-`. -/
example (ω : Oracle) (w : World) :
    ¬ subO.exp.safe ω (.cons (5 : Word) (.cons (3 : Word) .nil)) w := by
  simp [subO.exp, Exp.safe, Prim.ok, Args.denote, Atom.denote, Word.toNat_ofNat]

/-! ## Refused operations

A size has no wrapping, checked, bitwise or shift operators, since their results would depend on
the width of a word. Each is refused with a message that names the type. -/

/-- error: `+%` is not an operation on usize, which has only the checked `+ - * / %` and the comparisons: convert with `.toUInt64` for wrapping or bitwise arithmetic -/
#guard_msgs in
mp def wrapO (a b : usize) : usize := a +% b

/-- error: `&&&` is not an operation on usize, which has only the checked `+ - * / %` and the comparisons: convert with `.toUInt64` for wrapping or bitwise arithmetic -/
#guard_msgs in
mp def andO (a b : usize) : usize := a &&& b

/-- error: `+?` needs UInt64 or UInt8 operands, but this has type usize: sizes have no checked forms `+? -? *?`; convert with `.toUInt64` -/
#guard_msgs in
mp def chkO (a b : usize) : Result Unit usize := a +? b

/-- error: type mismatch: expected UInt64, but this has type usize -/
#guard_msgs in
mp def notO (a : usize) : usize := ~~~a

/-! ## A seeded bug

With the seeded bug `size-sub-swap`, the copy `midBug` of `mid` computes `lo + (lo - hi) / 2`,
which wraps, and its runs no longer give the midpoint. -/

#guard_msgs in
set_option mp.selftest.doMutant "size-sub-swap" in
set_option mp.autoSafe false in
mp def midBug (lo hi : usize) : usize := lo + (hi - lo) / 2

set_option mp.autoSafe false in
mp def midOk (lo hi : usize) : usize := lo + (hi - lo) / 2

#guard runsGive midOk.exp (.cons (10 : Word) (.cons (4 : Word) .nil)) (7 : Word)
#guard !runsGive midBug.exp (.cons (10 : Word) (.cons (4 : Word) .nil)) (7 : Word)
