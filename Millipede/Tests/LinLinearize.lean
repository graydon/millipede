module

public import Millipede.Compile.Linearize
public import Millipede.Compile.LinSem
meta import Millipede.Compile.Linearize
meta import Millipede.Compile.LinSem
public import Millipede.Compile.LinCalls
public import Millipede.Tests.E2EPrograms
meta import Millipede.Compile.LinCalls
meta import Millipede.Tests.E2EPrograms

/-!
# Tests of linearize

Each test runs a hand-written Flat function under the Flat semantics and its linearized code
under the Lin semantics, and compares the result words, the events, the cost, the bytes where the
data block was and the regions after the return. The functions use every form of Flat control:
`ite`, `block`, `loop`, `br` out of an `ite`, out of a loop and out of two levels, `ret` from
inside a loop, calls and system calls. Each `agrees` check evaluates, on one function, the premise and the conclusion of
`Linearize.Correctness`, which `Linearize.correct` proves for every function.

The suite catches a seeded bug: changing the `jnz` of `Linearize.stmt` to jump to the end label
`next + 1` instead of `next` makes the tests of `classify` and `nested` fail, and dropping the
`label next` placed after a block's body makes the tests of `sumTo`, `nested` and `fallsOff`
fail.
-/

namespace Millipede.Tests.LinLinearize

open Millipede.Flat

/-- The word width of the tests. -/
abbrev width : Nat := 64

/-- The caller's memory: one writable region of 64 bytes at address 1024, holding 0x41
everywhere. The data block of the function under test is placed at 4096, outside it. -/
def testMem : Memory :=
  { bytes := fun _ => 0x41, regions := [{ base := 1024, size := 64, writable := true }] }

/-- An oracle whose answer depends on the number of events so far. -/
def testOracle : Oracle := fun world _ => { result := world.length + 7, bytesOut := [1, 2, 3] }

/-- One callable symbol, `double`, which doubles its one argument word and records no event. -/
def testEnv : CallEnv width
  | "double", world, [arg], mem => some { results := [arg + arg], mem, world }
  | _, _, _, _ => none

/-- The Flat context of the tests. -/
def testCtx : Ctx width := { env := testEnv, oracle := testOracle, syscalls := .linux }

/-- The Lin setting that corresponds to `testCtx` with the data block at 4096. -/
def testSetting : Lin.Setting Nat width :=
  { oracle := testOracle, syscalls := .linux, calls := testEnv, dataAddr := 4096,
    clobbered := fun _ => false, junk := fun _ _ => 0 }

/-- What a test compares of a returned run: the result words as numbers, the events, the cost and
the 64 bytes of the test region. This is data. -/
structure Summary where
  /-- the result words -/
  results : List Nat
  /-- the events -/
  world : World
  /-- the cost charged by `tick` -/
  cost : Nat
  /-- the bytes where the data block was -/
  bytes : List UInt8
  /-- the regions of memory after the return -/
  regions : List Region
  deriving DecidableEq, Repr

/-- The summary of a returned run. -/
def summarize (out : Returned width) : Summary :=
  { results := out.outcome.results.map (·.toNat), world := out.outcome.world, cost := out.cost,
    bytes := out.outcome.mem.readBytes 4096 64, regions := out.outcome.mem.regions }

/-- The summary of a Flat run of `fn` on `args`, or `none` when it does not return. -/
def flatRun (fn : Flat.Fn) (args : List Nat) : Option Summary :=
  match fn.run testCtx 1000 4096 [] (args.map (BitVec.ofNat width)) testMem with
  | .returned out => some (summarize out)
  | _ => none

/-- The summary of a Lin run of the linearized `fn` on `args`, or `none` when it does not return
within 10000 steps. -/
def linRun (fn : Flat.Fn) (args : List Nat) : Option Summary :=
  match (Linearize.fn fn).run testSetting (args.map (BitVec.ofNat width)) testMem [] 10000 with
  | some (.returned out) => some (summarize out)
  | _ => none

/-- Whether the Flat run returns and the Lin run returns the same. -/
def agrees (fn : Flat.Fn) (args : List Nat) : Bool :=
  (flatRun fn args).isSome && flatRun fn args == linRun fn args

/-- The sum `0 + 1 + … + (n - 1)`, by a loop that a `br 1` out of an `ite` leaves. Slots: 0 is
`n`, 1 is `i`, 2 the sum, 3 a test. -/
def sumTo : Flat.Fn :=
  { name := "sumTo", params := 1, results := 1, slots := 4, dataBytes := 0,
    body :=
      .seq (.mov 1 (.imm 0)) <| .seq (.mov 2 (.imm 0)) <|
      .seq (.block (.loop
        (.seq (.bin 3 .ult (.slot 1) (.slot 0)) <|
         .seq (.ite (.slot 3) .skip (.br 1)) <|
         .seq (.bin 2 .add (.slot 2) (.slot 1)) <|
         .seq (.bin 1 .add (.slot 1) (.imm 1)) <|
         .seq (.tick 1) (.br 0)))) <|
      .ret [.slot 2] }

#guard (flatRun sumTo [10]).map (·.results) == some [45]
#guard agrees sumTo [0]
#guard agrees sumTo [1]
#guard agrees sumTo [10]

/-- 0 for zero, 1 for an argument below 100 and 2 otherwise, by nested `ite`s and falling
through. -/
def classify : Flat.Fn :=
  { name := "classify", params := 1, results := 1, slots := 3, dataBytes := 0,
    body :=
      .seq (.bin 1 .eq (.slot 0) (.imm 0)) <|
      .ite (.slot 1) (.ret [.imm 0]) <|
        .seq (.bin 2 .ult (.slot 0) (.imm 100)) <|
        .seq (.ite (.slot 2) (.mov 1 (.imm 1)) (.mov 1 (.imm 2))) <|
        .ret [.slot 1] }

#guard (flatRun classify [0]).map (·.results) == some [0]
#guard (flatRun classify [5]).map (·.results) == some [1]
#guard (flatRun classify [500]).map (·.results) == some [2]
#guard agrees classify [0]
#guard agrees classify [5]
#guard agrees classify [500]

/-- Count, in two nested loops of three and four turns, the inner turns, leaving both loops by
`br 2` from the inner one once the count reaches the argument, and returning from inside the
loops at the ninth turn when the argument is 50. -/
def nested : Flat.Fn :=
  { name := "nested", params := 1, results := 1, slots := 5, dataBytes := 0,
    body :=
      .seq (.mov 1 (.imm 0)) <| .seq (.mov 2 (.imm 0)) <|
      .seq (.block (.loop (.seq (.mov 3 (.imm 0)) <|
        .seq (.block (.loop
          (.seq (.bin 1 .add (.slot 1) (.imm 1)) <|
           .seq (.bin 4 .eq (.slot 1) (.slot 0)) <|
           .seq (.ite (.slot 4) (.br 3) .skip) <|
           .seq (.bin 4 .eq (.slot 0) (.imm 50)) <|
           .seq (.ite (.slot 4)
             (.seq (.bin 4 .eq (.slot 1) (.imm 9)) (.ite (.slot 4) (.ret [.imm 700]) .skip))
             .skip) <|
           .seq (.bin 3 .add (.slot 3) (.imm 1)) <|
           .seq (.bin 4 .ult (.slot 3) (.imm 4)) <|
           .ite (.slot 4) (.br 0) (.br 1)))) <|
        .seq (.bin 2 .add (.slot 2) (.imm 1)) <|
        .seq (.bin 4 .ult (.slot 2) (.imm 3)) <|
        .ite (.slot 4) (.br 0) .skip))) <|
      .ret [.slot 1] }

#guard (flatRun nested [5]).map (·.results) == some [5]
#guard (flatRun nested [50]).map (·.results) == some [700]
#guard (flatRun nested [100]).map (·.results) == some [12]
#guard agrees nested [5]
#guard agrees nested [50]
#guard agrees nested [100]


/-- Store a word in the data block, load it back, double it by a call, write three bytes of the
block by the `write` system call and read three bytes into it by `read`, returning the call's
result and the result of `read`. -/
def effects : Flat.Fn :=
  { name := "effects", params := 1, results := 2, slots := 6, dataBytes := 16,
    body :=
      .seq (.frameAddr 1 8) <|
      .seq (.store .w8 (.slot 1) 0 (.slot 0)) <|
      .seq (.load 2 .w8 (.slot 1) 0) <|
      .seq (.call "double" [.slot 2] [3]) <|
      .seq (.syscall [.imm 1, .imm 1, .slot 1, .imm 3] 4) <|
      .seq (.syscall [.imm 0, .imm 0, .slot 1, .imm 2] 5) <|
      .ret [.slot 3, .slot 5] }

#guard (flatRun effects [0x636261]).map (·.results) == some [0xc6c4c2, 8]
#guard agrees effects [0x636261]
#guard (flatRun effects [0x636261]).map (·.world.map (·.call.args)) == some [[1, 3], [0, 2]]
#guard (flatRun effects [0x636261]).map (·.world.map (·.call.bytesIn)) == some [[0x61, 0x62, 0x63], []]

/-- A function without results that falls off the end of its body after a `block` left by
`br 0`. -/
def fallsOff : Flat.Fn :=
  { name := "fallsOff", params := 0, results := 0, slots := 1, dataBytes := 0,
    body := .block (.seq (.tick 3) (.seq (.br 0) (.tick 100))) }

#guard (flatRun fallsOff []).map (·.cost) == some 3
#guard agrees fallsOff []

-- The return removes the region of the data block that the entry added.
#guard (flatRun effects [0x636261]).map (·.regions) == some testMem.regions

-- A data block placed over a region of the caller's memory is stuck in both semantics, and an
-- empty one, which shares no address with the region, is not.
#guard (effects.run testCtx 1000 1032 [] [BitVec.ofNat width 0x636261] testMem) matches .stuck
#guard ((Linearize.fn effects).run { testSetting with dataAddr := 1032 }
  [BitVec.ofNat width 0x636261] testMem [] 10000).isNone
#guard (sumTo.run testCtx 1000 1032 [] [BitVec.ofNat width 3] testMem) matches .returned _

end Millipede.Tests.LinLinearize


/-! ### LinCalls -/

/-!
# Tests of the bound on the callees of Lin code

Each test runs `Lin.callBound` on hand-written Lin code, in which the callee `f` costs 100 steps
and `g` costs 7, and checks what it finds: a callee called outside every cycle is paid once in the
potential at the entry, and a callee called on a cycle is paid for each unit of cost, at the least
rise per unit among those `callBound` tries that pays for its loop. The last test
checks that the three-module program `multi` of the end-to-end test declares a step bound that
adds its functions' costs along its chain of calls, 16,384 steps for a run of 128, where their
product would be 8,388,608.

The suite catches a seeded bug: making `Lin.cyclePerTick` count every call, as if every call lay on
a cycle, makes the tests of `straight`, `twoCalls` and `fourTicks` fail.
-/

namespace Millipede.Tests.LinCalls

open Millipede.Lin

/-- The costs of the callees of the tests. -/
def callCost : String → Nat
  | "f" => 100
  | "g" => 7
  | _ => 0

/-- Code that calls `f` once and returns. -/
def straight : List (Instr Nat) := [.tick 1, .call "f" [] [], .ret []]

/-- Code that calls `f` and then `g`, each once. -/
def twoCalls : List (Instr Nat) := [.tick 1, .call "f" [] [], .tick 1, .call "g" [] [], .ret []]

/-- A loop that charges a unit and calls `g` in each iteration, after a call of `f` before it. -/
def loop : List (Instr Nat) :=
  [.call "f" [] [], .label 0, .tick 1, .call "g" [] [], .jnz (.loc 0) 0, .ret []]

#guard callBound straight callCost = some ⟨100, 0⟩
#guard callBound twoCalls callCost = some ⟨107, 0⟩
#guard callBound loop callCost = some ⟨100, 7⟩

/-- A loop whose iteration charges four units and calls `g`, which costs less than two a unit. -/
def fourTicks : List (Instr Nat) :=
  [.call "f" [] [], .label 0, .tick 1, .tick 1, .tick 1, .tick 1, .call "g" [] [],
    .jnz (.loc 0) 0, .ret []]

#guard callBound fourTicks callCost = some ⟨100, 2⟩

-- a potential that does not fall along the calls is refused
#guard !checkCalls loop callCost #[0, 0, 0, 0, 0, 0] 7

-- the step bound the link of `multi` declares adds the costs of its functions along each chain of
-- calls, and is above the steps its run takes
#guard (E2E.machineRun E2E.multi).any fun (run, built) =>
  built.stepBound.any fun bound => run.steps ≤ bound && bound ≤ 16384

end Millipede.Tests.LinCalls
