module

public import Millipede.Meta.MpDef
public import Tests.A64Select
public import Millipede.Opt.Rules
meta import Millipede.Meta.MpDef
meta import Tests.A64Select
meta import Millipede.Opt.Rules

@[expose] public section

/-!
# Tests for sizes

A `usize` is a size, length, index or offset, held in a 64-bit word. It has the checked `+ - *`,
`/` and `%` and the comparisons, and it converts to and from words and bytes with `.toUInt64`,
`.toUInt8` and `.toUsize`. This suite elaborates functions over sizes, runs them in Lean and on
both machine models, and checks that each run agrees with the Lean function. It shows that the
obligations of size arithmetic are real, since a sum of arbitrary sizes has no `f.safe`, that a
product reaching `2^32` or a literal of `2^32` needs `requires Word.max = 2^64 - 1`, and that the
operations a size does not have are refused. It also checks that a size `/` or `%` by a power of
two becomes a shift or a mask, and that an obligation the analyser certifies is relaxed before
`mp_safe` runs. A copy of a function elaborated with the seeded bug `size-sub-swap`, which swaps
the operands of `-` on sizes, computes a different value, which the runs catch. The seeded bugs
`size-mul-wide` and `size-lit-wide` check a product or a literal against `2^64` and accept the
functions that the suite expects to be refused.
-/

namespace Millipede.Tests.Usize

open Millipede Millipede.Tests.Core Millipede.Tests.Select Millipede.Tests.A64Select

/-! ## Arithmetic, comparisons and conversions -/

/-- The midpoint of a range, whose obligations follow from `lo ≤ hi` and from `hi ≤ Word.max`,
which holds of every size argument. -/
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
def runsGive {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (env : Env varTypes) (v : t.carrier) : Bool :=
  (x64Run 5 oracle0 e env 100000).map (·.1) == some (Data.encodeBytes v) &&
    (a64Run oracle0 e env 100000).map (·.1) == some (Data.encodeBytes v)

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
a : UInt64
b : UInt64
hwf : ↑b ≤ Word.max ∧ ↑a ≤ Word.max
⊢ ↑a + ↑b ≤ Word.max -/
#guard_msgs in
mp def addO (a b : usize) : usize := a + b

/-- Twice the half of a size, whose obligation `x / 2 + x / 2 ≤ Word.max` holds because the
argument is a size and so at most `Word.max`. -/
mp def halves (x : usize) : usize := x / 2 + x / 2

/-- `halves.safe` assumes that its argument is well formed. -/
example : halves.SafeGoal = ∀ oracle w (x : Word), Env.wf (varTypes := [.usize]) (.cons x .nil) →
    halves.exp.safeWf oracle .nil (.cons x .nil) w := rfl
example := @halves.safe

/-- `mp def` proves that each Core term keeps values well formed, and a caller cites its callee's
theorem. -/
example : halves.exp.WfOk := halves.wfOk
example := @mid.wfOk

section
variable (n : Nat)

/-- A loop that runs `n` times, in a definition generic over the size `n`. -/
mp def countN (x : UInt64) : UInt64 := do
  let mut c := x
  for _ in 0...<n do
    c := c +% 1
  c

end

/-- `countN.wfOk` assumes that the loop's count is at most `Word.max + 1`, and an instance proves
it. -/
example : ∀ n, n ≤ Word.max + 1 → (countN.exp n).WfOk := countN.wfOk
mp def count4 (x : UInt64) : UInt64 := countN (n := 4) x
example : count4.exp.WfOk := count4.wfOk

/-- An instance whose count may exceed `Word.max + 1` gets no `wfOk`. -/
mp def countBig (x : UInt64) : UInt64 := countN (n := 2 ^ 33) x
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  unless env.contains `Millipede.Tests.Usize.count4.wfOk do throwError "count4.wfOk is missing"
  if env.contains `Millipede.Tests.Usize.countBig.wfOk then throwError "countBig.wfOk exists"

/-- A structure whose array holds sizes takes their instance, so its constructor keeps them well
formed. -/
structure Offs where
  offs : Arr usize 2
  n : UInt64
deriving Data

mp def offs0 : Offs := { offs := #v[1, 84], n := 0 }
example : offs0.exp.WfOk := offs0.wfOk

/-- The seeded bug: without that assumption the obligation fails on 32-bit targets, at the
64-bit word `2^64 - 1`. -/
example (h : Word.max = 2 ^ 32 - 1) :
    ¬ ∀ oracle w (x : Word), halves.exp.safeWf oracle .nil (.cons x .nil) w := by
  intro hall
  have := hall oracle0 World.init 0xFFFFFFFFFFFFFFFF
  simp [halves.exp, Exp.safeWf, Exp.denote, Prim.denote, Prim.ok, Args.denote, Atom.denote] at this
  omega

/-- The obligation is exactly that the sum is at most the largest size. -/
example (oracle : Oracle) (w : World) (a b : Word) :
    addO.exp.safe oracle .nil (.cons b (.cons a .nil)) w ↔ a.toNat + b.toNat ≤ Word.max := by
  simp [addO.exp, Exp.safe, Prim.ok, Args.denote, Atom.denote]

set_option mp.autoSafe false in
mp def subO (a b : usize) : usize := a - b

/-- A difference below zero refutes the obligation of `-`. -/
example (oracle : Oracle) (w : World) :
    ¬ subO.exp.safe oracle .nil (.cons (5 : Word) (.cons (3 : Word) .nil)) w := by
  simp [subO.exp, Exp.safe, Prim.ok, Args.denote, Atom.denote]

/-! ## The largest size

The obligations of sizes bound a result by `Word.max`, which is `2^32 - 1` or `2^64 - 1`, so a
function proved safe without knowing which is safe on every target. `area16` multiplies by
`2^16` a size below `2^16`, which fits in 32 bits. `area17` lets the product reach `2^32`, which
fits only in 64 bits, so its obligations are not discharged and the message suggests the
`requires`, with which `area64` is safe. -/

mp def area16 (x : usize) requires x < 65536 : usize := x * 65536

example := @area16.safe

/-- info: the obligations of `area17` were not discharged automatically; prove them with `mp prove area17.safe := …` (the goal is `area17.SafeGoal`); left:
x : UInt64
h : ↑x < 65537
hwf : ↑x ≤ Word.max
⊢ ↑x * 65536 ≤ Word.max
the obligations hold when sizes are 64-bit: if `area17` needs that, add `Word.max = 2^64 - 1` to its `requires` -/
#guard_msgs in
mp def area17 (x : usize) requires x < 65537 : usize := x * 65536

mp def area64 (x : usize) requires x < 65537 ∧ Word.max = 2 ^ 64 - 1 : usize := x * 65536

example := @area64.safe

/-- Without the assumption the obligation of `area17` fails on a 32-bit target, so no proof that
is ignorant of `Word.max` exists. -/
example (oracle : Oracle) (w : World) (h : Word.max = 2 ^ 32 - 1) :
    ¬ area17.exp.safe oracle .nil (.cons (65536 : Word) .nil) w := by
  simp [area17.exp, Exp.safe, Prim.ok, Args.denote, Atom.denote, h]

-- A literal size is below `2^32`, and a larger one is a conversion with its obligation.
/-- error: the size literal 4294967296 is above 2^32 - 1, the largest size on every target; write `(4294967296 : UInt64).toUsize`, whose obligation holds when `Word.max = 2^64 - 1` -/
#guard_msgs in
mp def bigLit : usize := 4294967296

mp def bigLit64 requires Word.max = 2 ^ 64 - 1 : usize := (4294967296 : UInt64).toUsize

example := @bigLit64.safe

/-! ## Division by a power of two

The pass `strength` replaces a size `/` or `%` by a power of two with a shift or a mask, as it
does on words, because a size is held in a word and the divisor is not zero. A divisor that is
not a power of two stays. -/

/-- `x / d` on a size, with `x` the only variable. -/
def sizeDiv (d : UInt64) : Exp [] [.usize] .usize := .prim .divW (.cons v0 (.cons (.lit d) .nil))

/-- `x % d` on a size. -/
def sizeMod (d : UInt64) : Exp [] [.usize] .usize := .prim .modW (.cons v0 (.cons (.lit d) .nil))

example : Opt.strengthPass.run (sizeDiv 8) = .prim .shrW (.cons v0 (.cons (.lit 3) .nil)) := rfl
example : Opt.strengthPass.run (sizeMod 8) = .prim .bandW (.cons v0 (.cons (.lit 7) .nil)) := rfl
example : Opt.strengthPass.run (sizeDiv 6) = sizeDiv 6 := rfl

/-- The sum of the quotient and the remainder of a size by 8. -/
mp def eighth (x : usize) : usize := x / 8 + x % 8

-- The reduced term is cheaper on x64 and computes the same value.
example : (Opt.strengthPass.run eighth.exp).cost X64.costModel .nil .copy < eighth.exp.cost X64.costModel .nil .copy := by
  decide
example : ((Opt.strengthPass.run eighth.exp).denote oracle0 .nil (.cons (100 : Word) .nil) World.init).1.1 = 16 := by
  decide +kernel

/-! ## Certified size obligations

When the interval analyser certifies an obligation of size arithmetic, the obligated operation is
replaced by the word operation in the relaxed term that `mp_safe` receives, so `mp_safe` does not
see that obligation. The analyser never certifies a `Slots` cell, so the function `cellNext`
below reaches `mp_safe` with the cell's obligation alone. -/

/-- A full cell plus the next index, where `k ≤ 2` bounds `k + 1`. -/
mp def cellNext (s : Slots UInt64 4) (k : usize) requires s.isFull k = true ∧ k ≤ 2 :
    UInt64 :=
  s[k] +% (k + 1).toUInt64
example := @cellNext.relaxed
example := @cellNext.safe
-- The addition of sizes is the one obligated primitive of the term. The analyser certifies it,
-- and the relaxed term has no obligated primitive left.
example : cellNext.exp.nuwCount = 1 := by decide
example : (cellNext.exp.relax true (Analysis.AEnv.ofItvs [⟨0, 2⟩])).2 = [true] := by decide
example : cellNext.expR.nuwCount = 0 := by decide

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

/-- error: `~~~` is not an operation on usize, which has only the checked `+ - * / %` and the comparisons: convert with `.toUInt64` for wrapping or bitwise arithmetic -/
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

/-! With the seeded bug `size-mul-wide`, a product of sizes wraps instead of being checked, and the copy
`area17Bug` of `area17` is proved safe without the assumption of 64-bit sizes, which the message
expected for `area17` rules out. -/

#guard_msgs in
set_option mp.selftest.doMutant "size-mul-wide" in
mp def area17Bug (x : usize) requires x < 65537 : usize := x * 65536

example := @area17Bug.safe

/-! With the seeded bug `size-lit-wide`, a literal of `2^32` is accepted as a size without the
assumption of 64-bit sizes, which the error expected for `bigLit` rules out. -/

#guard_msgs in
set_option mp.selftest.doMutant "size-lit-wide" in
mp def bigLitBug : usize := 4294967296

example : bigLitBug.run = 4294967296 := by decide
