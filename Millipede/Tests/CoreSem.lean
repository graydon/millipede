module

public import Millipede.Core.Sem
public import Millipede.Core.Layout
public import Millipede.Core.Interval
meta import Millipede.Core.Sem
meta import Millipede.Core.Layout

/-!
# Tests of the Core semantics and layout

The tests evaluate two functions of the language document, `kindOf` and `capped`, written as
Core terms by hand, and check their results in the kernel with `decide`. Further tests check
that the semantics is stuck where an obligation fails, that a `&mut` parameter's final value is
given back and written through the caller's reference, that an extern call records its event,
and that a value's encoding decodes back to it.

The suite catches seeded bugs: dropping the test `h - l ≤ limit` from the loop case of
`Exp.eval` makes `loopOverLimit_stuck` fail, and dropping the test `a + b < size` from
`BinOp.apply` makes `add_overflow_stuck` fail.
-/

namespace Millipede.Core.Tests

/-- The context of the tests: 64-bit words, no functions and an oracle that answers every call
with the word 5 and the bytes 1, 2, 3. -/
def ctx : Ctx where
  width := .w64
  env := fun _ _ _ => none
  oracle := fun _ _ => ⟨5, [1, 2, 3]⟩

/-- `kindOf` of the language document, with its loop bound `bound`, which is 3 in the
document:

```
mp def kindOf (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 91, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3
```
-/
def kindOfWith (bound : Nat) : Fn where
  name := "kindOf"
  sig := ⟨[.u64], .u64⟩
  body :=
    -- openers is 0, c is 1
    .letIn (.arr .u64 3) (.mk (.arr .u64 3) [.lit .u64 40, .lit .u64 91, .lit .u64 123]) <|
    .seq
      -- i is 0, openers 1, c 2
      (.loop .u64 (.lit .u64 0) (.lit .u64 bound) bound <|
        -- k is 0, i 1, openers 2, c 3
        .letIn .usize (.un .toUsize .u64 (.var 0)) <|
        -- x is 0, k 1, i 2, openers 3, c 4
        .letIn .u64 (.read (.index (.var 2) (.var 0))) <|
        -- the comparison sees x as 0 and c as 4, and its body sees b as 0, x 1, k 2, i 3
        .letIn .bool (.bin .eq .u64 (.var 0) (.var 4)) <|
        .ite (.var 0) (.ret (.var 3)) (.atom .unit))
      (.ret (.lit .u64 3))

/-- `kindOf` as the document writes it. -/
def kindOf : Fn := kindOfWith 3

/-- The result of a function on arguments in the empty world, if it is not stuck. -/
def resultOf (f : Fn) (args : List Val) : Option Val :=
  (f.meaning ctx args []).map (·.result)

example : resultOf kindOf [.u64 40] = some (.u64 0) := by decide
example : resultOf kindOf [.u64 91] = some (.u64 1) := by decide
example : resultOf kindOf [.u64 123] = some (.u64 2) := by decide
example : resultOf kindOf [.u64 7] = some (.u64 3) := by decide

/-- A loop one iteration too long indexes past the end of `openers` and is stuck. -/
theorem kindOfPastEnd_stuck : resultOf (kindOfWith 4) [.u64 7] = none := by decide

/-- A loop whose bound exceeds its static limit is stuck. -/
theorem loopOverLimit_stuck : resultOf
    { kindOf with body := .loop .u64 (.lit .u64 0) (.lit .u64 4) 3 (.atom .unit) }
    [.u64 7] = none := by decide

/-- `capped` of the language document, whose bound `min n 5` is computed before the loop:

```
mp def capped (n : UInt64) : UInt64 := do
  let mut n := n
  let mut c := 0
  for i in 0...<min n 5 do
    n := n +% 1
    c := c +% 1
  c *% 100 +% n
```
-/
def capped : Fn where
  name := "capped"
  sig := ⟨[.u64], .u64⟩
  body :=
    -- n' is 0, n 1
    .letIn .u64 (.atom (.var 0)) <|
    -- c is 0, n' 1, n 2
    .letIn .u64 (.atom (.lit .u64 0)) <|
    -- lt is 0, c 1, n' 2, n 3
    .letIn .bool (.bin .lt .u64 (.var 1) (.lit .u64 5)) <|
    -- hi is 0, lt 1, c 2, n' 3, n 4
    .letIn .u64 (.ite (.var 0) (.atom (.var 2)) (.atom (.lit .u64 5))) <|
    .seq
      -- i is 0, hi 1, lt 2, c 3, n' 4, n 5
      (.loop .u64 (.lit .u64 0) (.var 0) 5 <|
        .seq (.assign (.var 4) (.bin .addW .u64 (.var 4) (.lit .u64 1)))
          (.assign (.var 3) (.bin .addW .u64 (.var 3) (.lit .u64 1))))
      -- the product sees c as 2, and its body sees t as 0, hi 1, lt 2, c 3, n' 4, n 5
      (.letIn .u64 (.bin .mulW .u64 (.var 2) (.lit .u64 100)) <|
        .bin .addW .u64 (.var 0) (.var 4))

example : resultOf capped [.u64 2] = some (.u64 204) := by decide
example : resultOf capped [.u64 10] = some (.u64 515) := by decide
example : resultOf capped [.u64 (2 ^ 64 - 1)] = some (.u64 504) := by decide

/-- `mulHi` gives the high word of the product of two words, and it is not defined on bytes. -/
example : resultOf { capped with body := .bin .mulHi .u64 (.var 0) (.var 0) } [.u64 (2 ^ 64 - 1)]
    = some (.u64 (2 ^ 64 - 2)) := by decide
example : resultOf { capped with body := .bin .mulHi .u64 (.var 0) (.lit .u64 (2 ^ 63)) }
    [.u64 6] = some (.u64 3) := by decide
example : resultOf { capped with sig := ⟨[.u8], .u8⟩, body := .bin .mulHi .u8 (.var 0) (.var 0) }
    [.u8 255] = none := by decide

/-- A plain addition that does not fit is stuck. -/
theorem add_overflow_stuck :
    resultOf { capped with body := .bin .add .u64 (.var 0) (.lit .u64 1) } [.u64 (2 ^ 64 - 1)]
      = none := by decide

/-- `bump (p : &mut UInt64) : Unit` adds one to the value `p` refers to. -/
def bump : Fn where
  name := "bump"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    -- x is 0, p 1
    .letIn .u64 (.read (.deref (.var 0))) <|
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- The final value of `bump`'s `&mut` parameter is its argument plus one. -/
example : (bump.meaning ctx [.u64 41] []).map (·.finals) = some [.u64 42] := by decide

/-- `twice (x : UInt64) : UInt64` calls `bump` on a reference to its local copy of `x` twice. -/
def twice : Fn where
  name := "twice"
  sig := ⟨[.u64], .u64⟩
  body :=
    -- y is 0, x 1
    .letIn .u64 (.atom (.var 0)) <|
    -- r is 0, y 1, x 2
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .ret (.var 1)

/-- The context in which `bump` means what its body says. -/
def ctxBump : Ctx := { ctx with env := fun sym =>
    if sym = "bump" then bump.meaning ctx else ctx.env sym }

example : (twice.meaning ctxBump [.u64 40] []).map (·.result) = some (.u64 42) := by decide

/-- In the context with no functions the call of `bump` is stuck. -/
example : (twice.meaning ctx [.u64 40] []).map (·.result) = none := by decide

/-- `readInto (buf : &mut [UInt8]) : UInt64` reads into a byte slice with system call 0. -/
def readInto : Fn where
  name := "readInto"
  sig := ⟨[.slice true .u8], .u64⟩
  body :=
    -- fd is 0, buf 1
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .call (.syscall 0) ⟨[.u64, .slice true .u8], .u64⟩ [.var 0, .var 1]

/-- The call records an event with the descriptor and the slice's length as words, and the
answer's bytes are laid over the slice. -/
example : (readInto.meaning ctx [.agg [.u8 9, .u8 9, .u8 9, .u8 9]] [] =
    some { result := .u64 5, finals := [.agg [.u8 1, .u8 2, .u8 3, .u8 9]],
           world := [⟨⟨.syscall 0, [0, 4], []⟩, ⟨5, [1, 2, 3]⟩⟩] }) := by decide

/-- An enum of a word, a byte and a pair, whose payload starts after the tag word. -/
def tyE : Ty := .enum (.cons .u64 (.cons .u8 (.cons (.pair .u8 .u64) .nil))) false

example : tyE.shape .w64 = ⟨24, 8⟩ := by decide
example : TyList.fieldOffsets .w64 (.cons .u8 (.cons .u64 .nil)) = [0, 8] := by decide
example : tyE.encode .w64 (.enum 2 (.agg [.u8 7, .u64 300])) =
    some [2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 44, 1, 0, 0, 0, 0, 0, 0] := by decide
example : ((tyE.encode .w64 (.enum 2 (.agg [.u8 7, .u64 300]))).bind (tyE.decode .w64)) =
    some (.enum 2 (.agg [.u8 7, .u64 300])) := by decide

/-! The interval analysis shows `kindOf` safe and fails on the loop that runs one iteration too
far. It also fails on `capped`, because the range of `if n < 5 then n else 5` that it computes
forgets the test, so it cannot show that the loop's bound is at most 5. -/

example : kindOf.body.check [.range .u64 0 (2 ^ 64 - 1)] false = some .top := by decide
example : capped.body.check [.range .u64 0 (2 ^ 64 - 1)] false = none := by decide

/-- `kindOf` is safe on every target, for any specs of its callees, by the analysis. -/
theorem kindOf_safe (width : Width) (specs : Specs) :
    kindOf.Safe width specs ⟨kindOf.sig, .trivial⟩ :=
  Fn.safe_of_check rfl (by decide)
example : (kindOfWith 4).body.check [.range .u64 0 (2 ^ 64 - 1)] false = none := by decide

/-! A signed operation on numbers that stand for themselves, below half the type's size, is
analysed as the unsigned one, and so is a conversion between types that hold them. A negative
number, such as the literal -1, is left to the other tactics. -/

example : (Exp.bin .add .i32 (.var 0) (.lit .i32 7)).check [.range .i32 0 1000] false =
    some (.range .i32 7 1007) := by decide
example : (Exp.bin .mul .i64 (.var 0) (.var 0)).check [.range .i64 2 1000] false =
    some (.range .i64 4 1000000) := by decide
example : (Exp.bin .shr .i64 (.var 0) (.lit .i64 3)).check [.range .i64 0 1000] false =
    some (.range .i64 0 1000) := by decide
example : (Exp.un (.conv .i64) .i32 (.var 0)).check [.range .i32 5 1000] false =
    some (.range .i64 5 1000) := by decide
example : (Exp.bin .add .i32 (.var 0) (.lit .i32 4294967295)).check [.range .i32 0 1000] false =
    none := by decide
example : (Exp.bin .add .i32 (.var 0) (.var 0)).check [.range .i32 0 2147483647] false =
    none := by decide

end Millipede.Core.Tests
