module

public import Millipede.Compile.Lower
public import Millipede.Compile.FlatSem
public import Millipede.Core.Sem
meta import Millipede.Compile.Lower
meta import Millipede.Compile.FlatSem
meta import Millipede.Core.Sem

/-!
# Tests of lower

Each test lowers a hand-written Core function, runs the Core function under the Core semantics
and the lowered function under the Flat semantics, and checks that both give the same result. A
scalar result is compared with the result word, a result of two words with the two words, and a
result through a hidden pointer with the bytes the lowered code writes. The functions cover
loops with `return` inside, arrays, `match`, checked arithmetic, `&mut` parameters across calls,
slices, small structures passed in a word and a system call.

The suite catches seeded bugs: making the loop's exit test `ule` instead of `ult` in
`Lower.lowerExp` makes the tests of `capped` fail, and dropping the masks of `Lower.binOpOf`
makes the test of `wrapByte` fail.
-/

namespace Millipede.Tests.FrontLower

open Millipede.Core

/-- The word width of the tests in bits. -/
abbrev bits : Nat := 64

/-- A memory of zeros with one writable region `[12288, 20480)`, above the data blocks of the
runs, which lie from 4096. -/
def mem0 : Memory := { bytes := fun _ => 0, regions := [⟨12288, 8192, true⟩] }

/-- The oracle of the Core tests, which answers every call with the word 5 and the bytes 1, 2,
3. -/
def oracle : Oracle := fun _ _ => ⟨5, [1, 2, 3]⟩

/-- The Flat environment in which the functions of `fns` mean their own runs, a call at depth
`depth` placing the callee's data block 1 KiB above its caller's, and other symbols are
stuck. -/
def flatEnv (fns : List Flat.Fn) : Nat → CallEnv bits
  | 0 => fun _ _ _ _ => none
  | depth + 1 => fun sym world args mem =>
    match fns.find? (·.name == sym) with
    | none => none
    | some f =>
      let ctx : Flat.Ctx bits := { env := flatEnv fns depth, oracle, syscalls := .linux }
      match f.run ctx 10000 (4096 + 1024 * (8 - depth)) world args mem with
      | .returned r => some r.outcome
      | _ => none

/-- The lowered functions of a list of Core functions, or none when one is refused. -/
def lowerAll (fns : List Core.Fn) : Option (List Flat.Fn) :=
  match fns.mapM (Lower.lowerFn .w64) with
  | .ok fs => some fs
  | .error _ => none

/-- Run the lowered form of the last function of `fns`, with the others callable, on argument
words from the memory `mem`, its data block at 4096. -/
def runFlat (fns : List Core.Fn) (args : List Nat) (mem : Memory := mem0) :
    Option (Flat.Returned bits) :=
  match lowerAll fns with
  | none => none
  | some flats =>
    match flats.getLast? with
    | none => none
    | some f =>
      let ctx : Flat.Ctx bits := { env := flatEnv flats 8, oracle, syscalls := .linux }
      match f.run ctx 10000 4096 [] (args.map (BitVec.ofNat bits)) mem with
      | .returned r => some r
      | _ => none

/-- The result words of a Flat run as numbers. -/
def flatWords (fns : List Core.Fn) (args : List Nat) (mem : Memory := mem0) : Option (List Nat) :=
  (runFlat fns args mem).map fun r => r.outcome.results.map (·.toNat)

/-- The Core result of the last function of `fns`, with the others callable. -/
def coreResult (fns : List Core.Fn) (args : List Val) : Option CallResult :=
  let rec env : List Core.Fn → Env
    | [] => fun _ _ _ => none
    | f :: rest => fun sym =>
      if sym = f.name then f.meaning { width := .w64, env := env rest, oracle } else env rest sym
  match fns.reverse with
  | [] => none
  | f :: rest => f.meaning { width := .w64, env := env rest, oracle } args []

/-- The number of a scalar value. -/
def scalarOf : Option Val → Option Nat
  | some (.scalar _ n) => some n
  | _ => none

/-- Whether the Core and the Flat runs of a function with one scalar result agree on scalar
arguments. -/
def agreeScalar (fns : List Core.Fn) (args : List Val) : Bool :=
  let words := args.filterMap fun v => scalarOf (some v)
  match scalarOf ((coreResult fns args).map (·.result)), flatWords fns words with
  | some n, some [w] => n == w
  | _, _ => false

/-! ## The functions of the Core tests -/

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
def kindOfWith (bound : Nat) : Core.Fn where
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
def kindOf : Core.Fn := kindOfWith 3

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
def capped : Core.Fn where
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

/-- `bump (p : &mut UInt64) : Unit` adds one to the value `p` refers to. -/
def bump : Core.Fn where
  name := "bump"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    -- x is 0, p 1
    .letIn .u64 (.read (.deref (.var 0))) <|
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- `twice (x : UInt64) : UInt64` calls `bump` on a reference to its local copy of `x` twice. -/
def twice : Core.Fn where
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

/-- `readInto (buf : &mut [UInt8]) : UInt64` reads into a byte slice with system call 0. -/
def readInto : Core.Fn where
  name := "readInto"
  sig := ⟨[.slice true .u8], .u64⟩
  body :=
    -- fd is 0, buf 1
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .call (.syscall 0) ⟨[.u64, .slice true .u8], .u64⟩ [.var 0, .var 1]

/-! ## Scalars, arrays and loops -/

#guard [40, 91, 123, 7, 0].all fun c => agreeScalar [kindOf] [.u64 c]
#guard flatWords [kindOf] [91] == some [1]
#guard [0, 2, 5, 10, 2 ^ 64 - 1].all fun n => agreeScalar [capped] [.u64 n]
#guard flatWords [capped] [2] == some [204]

-- A function without word loops charges one unit of cost for each Core node it evaluates.
#guard ((runFlat [capped] [10]).map (·.cost)) ==
  ((capped.body.eval { width := .w64, env := fun _ _ _ => none, oracle }
      { cells := [.u64 10], world := [], steps := 0 }).map (·.state.steps))

/-- `wrapByte (a b : UInt8) : UInt8 := a +% b`, which wraps at 256. -/
def wrapByte : Core.Fn where
  name := "wrapByte"
  sig := ⟨[.u8, .u8], .u8⟩
  body := .bin .addW .u8 (.var 1) (.var 0)

#guard agreeScalar [wrapByte] [.u8 200, .u8 100]
#guard flatWords [wrapByte] [200, 100] == some [44]

/-- `widen (a : UInt8) (b : Bool) : UInt64`, which is `a` when `b` holds and 0 otherwise. -/
def widen : Core.Fn where
  name := "widen"
  sig := ⟨[.u8, .bool], .u64⟩
  body := .ite (.var 0) (.un .toU64 .u8 (.var 1)) (.atom (.lit .u64 0))

-- a C caller may leave garbage above a narrow argument's bytes, which the callee clears
#guard flatWords [widen] [0xAB + 0x5A5A00, 1 + 0x3300] == some [0xAB]
#guard flatWords [widen] [0xAB + 0x5A5A00, 0 + 0x3300] == some [0]

/-! ## Calls and references -/

#guard agreeScalar [bump, twice] [.u64 40]
#guard flatWords [bump, twice] [40] == some [42]

/-! ## Enums, `match` and checked arithmetic -/

/-- `addOr (a b : UInt64) : UInt64`, which is `a + b` when it fits and 0 otherwise:
`match a +? b with | ok s => s | err _ => 0`. -/
def addOr : Core.Fn where
  name := "addOr"
  sig := ⟨[.u64, .u64], .u64⟩
  body :=
    -- r is 0, b 1, a 2
    .letIn (.result .unit .u64) (.checked .add .u64 (.var 1) (.var 0)) <|
    .matchEnum (.var 0) (.ofList [.atom (.var 0), .atom (.lit .u64 0)])

#guard agreeScalar [addOr] [.u64 3, .u64 4]
#guard agreeScalar [addOr] [.u64 (2 ^ 64 - 1), .u64 1]
#guard flatWords [addOr] [2 ^ 64 - 1, 1] == some [0]

/-- `classify (x : UInt64) : UInt64`, a `switch` with two cases and a default. -/
def classify : Core.Fn where
  name := "classify"
  sig := ⟨[.u64], .u64⟩
  body := .switch (.var 0) [10, 20] (.ofList [.atom (.lit .u64 1), .atom (.lit .u64 2)])
    (.atom (.lit .u64 0))

#guard [10, 20, 30].all fun x => agreeScalar [classify] [.u64 x]

/-! ## Aggregates across calls -/

/-- `swap (a b : UInt64) : UInt64 × UInt64`, whose 16-byte result returns in two words. -/
def swap : Core.Fn where
  name := "swap"
  sig := ⟨[.u64, .u64], .pair .u64 .u64⟩
  body := .mk (.pair .u64 .u64) [.var 0, .var 1]

#guard flatWords [swap] [1, 2] == some [2, 1]
#guard (coreResult [swap] [.u64 1, .u64 2]).map (·.result) == some (.agg [.u64 2, .u64 1])

/-- `triple (x : UInt64)`, whose 24-byte result goes through a hidden pointer. -/
def triple : Core.Fn where
  name := "triple"
  sig := ⟨[.u64], .struct (.ofList [.u64, .u8, .u64]) false⟩
  body := .mk (.struct (.ofList [.u64, .u8, .u64]) false) [.var 0, .lit .u8 7, .var 0]

-- The hidden result buffer of `triple` is at 12288; the result word is that address and the
-- buffer holds the encoding of the Core result, padding zero.
#guard flatWords [triple] [12288, 300] == some [12288]
#guard ((runFlat [triple] [12288, 300]).map fun r => r.outcome.mem.readBytes 12288 24) ==
  ((coreResult [triple] [.u64 300]).bind fun r =>
    (Ty.struct (.ofList [.u64, .u8, .u64]) false).encode .w64 r.result)

/-- `firstOf (p : UInt8 × UInt8) : UInt8`, whose two-byte parameter arrives in one word. -/
def firstOf : Core.Fn where
  name := "firstOf"
  sig := ⟨[.pair .u8 .u8], .u8⟩
  body := .read (.field (.var 0) 1)

#guard flatWords [firstOf] [3 + 5 * 256] == some [5]
#guard (coreResult [firstOf] [.agg [.u8 3, .u8 5]]).map (·.result) == some (.u8 5)

-- A struct wider than a word passed by value is refused, with a message that says to pass it
-- by reference.
#guard match Lower.lowerFn .w64 { swap with sig := ⟨[.pair .u64 .u64], .u64⟩ } with
  | .error msg => (msg.splitOn "pass it by reference").length == 2
  | .ok _ => false

/-! ## Slices and system calls -/

/-- `sumBytes (s : &[UInt8]) : UInt64`, the sum of a slice's bytes. -/
def sumBytes : Core.Fn where
  name := "sumBytes"
  sig := ⟨[.slice false .u8], .u64⟩
  body :=
    -- n is 0, s 1
    .letIn .usize (.len (.var 0)) <|
    -- acc is 0, n 1, s 2
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .seq
      -- i is 0, acc 1, n 2, s 3
      (.loop .usize (.lit .usize 0) (.var 1) 16 <|
        -- the read sees i as 0 and s as 3, and its body sees b as 0, i 1, acc 2
        .letIn .u8 (.read (.index (.var 3) (.var 0))) <|
        -- w is 0, b 1, i 2, acc 3
        .letIn .u64 (.un .toU64 .u8 (.var 0)) <|
        .assign (.var 3) (.bin .addW .u64 (.var 3) (.var 0)))
      (.atom (.var 0))

/-- `fillTwo (s : &mut [UInt8]) : Unit`, which writes 7 to the first element of an exclusive
slice of its parameter. -/
def fillTwo : Core.Fn where
  name := "fillTwo"
  sig := ⟨[.slice true .u8], .unit⟩
  body :=
    .letIn (.slice true .u8) (.slice true (.var 0) (.lit .usize 1) (.lit .usize 3)) <|
    .assign (.index (.var 0) (.lit .usize 0)) (.atom (.lit .u8 7))

/-- A memory holding the bytes 1 to 5 at 12288. -/
def memBytes : Memory := mem0.writeBytes 12288 [1, 2, 3, 4, 5]

#guard flatWords [sumBytes] [12288, 5] memBytes == some [15]
#guard scalarOf ((coreResult [sumBytes] [.agg [.u8 1, .u8 2, .u8 3, .u8 4, .u8 5]]).map
  (·.result)) == some 15

-- `readInto` makes system call 0 on a slice of 4 bytes at 12288, whose first three bytes the
-- oracle's answer overwrites; both runs record the same event.
#guard flatWords [readInto] [12288, 4] memBytes == some [5]
#guard ((runFlat [readInto] [12288, 4] memBytes).map fun r => r.outcome.mem.readBytes 12288 5) ==
  some [1, 2, 3, 4, 5]
#guard ((runFlat [readInto] [12288, 4] memBytes).map fun r => r.outcome.world) ==
  (coreResult [readInto] [.agg [.u8 1, .u8 2, .u8 3, .u8 4]]).map (·.world)

/-- `step` of the program `hello`: `write(1, &(*root)[0...<3])`, then `exit(0)`, with the root
behind a reference. -/
def helloStep : Core.Fn where
  name := "hello_step"
  sig := ⟨[.ref true (.arr .u8 3)], .unit⟩
  body :=
    .letIn (.slice false .u8) (.slice false (.deref (.var 0)) (.lit .usize 0) (.lit .usize 3)) <|
    .letIn .u64 (.call (.syscall 1) ⟨[.u64, .slice false .u8], .u64⟩ [.lit .u64 1, .var 0]) <|
    .letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.lit .u64 0]) (.atom .unit)

-- both runs record a write of the root's three bytes and then an exit
#guard ((runFlat [helloStep] [12288] (mem0.writeBytes 12288 [104, 105, 10])).map
    fun r => r.outcome.world) ==
  (coreResult [helloStep] [.agg [.u8 104, .u8 105, .u8 10]]).map (·.world)
#guard ((runFlat [helloStep] [12288] (mem0.writeBytes 12288 [104, 105, 10])).map
    fun r => r.outcome.world.map (·.call)) ==
  some [⟨.syscall 1, [1, 3], [104, 105, 10]⟩, ⟨.syscall 60, [0], []⟩]

end Millipede.Tests.FrontLower
