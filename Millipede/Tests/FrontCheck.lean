module

public import Millipede.Compile.Borrow
meta import Millipede.Compile.Borrow

/-!
# Tests of the checks

Each test runs the type, signature, linearity and borrow checks on a hand-written Core function
and checks that it is accepted, or refused with a message that names the fault. The accepted
functions use a borrow passed to calls, a borrow that ends before its place is written, a
linear `Result` taken apart by a `match`, and a linear variable moved and assigned again.

The suite catches seeded bugs: dropping the test `live.contains loan.holder` from
`Borrow.access` refuses `borrowThenWrite`, dropping the test of `m.contains lvl` from the scope
end in `Borrow.endScope` accepts `dropResult`, and making an element of a slice writable whatever
the slice's exclusivity in `Check.placeWritable` accepts `writeShared`.
-/

namespace Millipede.Tests.FrontCheck

open Millipede.Core

/-- Run all the checks on a module of one function, given the functions it may call. -/
def checkOne (f : Fn) (imports : List (String × Sig) := []) : Except String Unit := do
  let m : Module := { name := "test", fns := [f], imports }
  Check.module .w64 m
  Borrow.module .w64 m

/-- Whether the checks accept a function. -/
def accepts (f : Fn) (imports : List (String × Sig) := []) : Bool :=
  match checkOne f imports with
  | .ok () => true
  | .error _ => false

/-- Whether the checks refuse a function with a message containing `fragment`. -/
def refuses (f : Fn) (fragment : String) (imports : List (String × Sig) := []) : Bool :=
  match checkOne f imports with
  | .ok () => false
  | .error msg => (msg.splitOn fragment).length > 1

/-- The signature of `bump (p : &mut UInt64) : Unit`. -/
def bumpSig : Sig := ⟨[.ref true .u64], .unit⟩

/-- `kindOf` of the language document, as in the tests of lower. -/
def kindOf : Fn where
  name := "kindOf"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u64 3) (.mk (.arr .u64 3) [.lit .u64 40, .lit .u64 91, .lit .u64 123]) <|
    .seq
      (.loop .u64 (.lit .u64 0) (.lit .u64 3) 3 <|
        .letIn .usize (.un .toUsize .u64 (.var 0)) <|
        .letIn .u64 (.read (.index (.var 2) (.var 0))) <|
        .letIn .bool (.bin .eq .u64 (.var 0) (.var 4)) <|
        .ite (.var 0) (.ret (.var 3)) (.atom .unit))
      (.ret (.lit .u64 3))

#guard accepts kindOf

/-- `twice`, which calls the import `bump` twice through one exclusive reference to a local. -/
def twice : Fn where
  name := "twice"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.call (.fn "bump") bumpSig [.var 0]) <|
    .seq (.call (.fn "bump") bumpSig [.var 0]) <|
    .ret (.var 1)

#guard accepts twice [("bump", bumpSig)]
-- a call of a function that is neither defined before nor imported is refused
#guard refuses twice "neither defined before nor imported"
-- a call with a signature other than the declared one is refused
#guard refuses twice "does not declare" [("bump", ⟨[.ref false .u64], .unit⟩)]

/-- A borrow whose reference is no longer used, followed by a write of the borrowed place. -/
def borrowThenWrite : Fn where
  name := "borrowThenWrite"
  sig := ⟨[.u64], .u64⟩
  body :=
    -- y is 0, x 1
    .letIn .u64 (.atom (.var 0)) <|
    -- r is 0, y 1
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.call (.fn "bump") bumpSig [.var 0]) <|
    .seq (.assign (.var 1) (.atom (.lit .u64 7))) <|
    .ret (.var 1)

#guard accepts borrowThenWrite [("bump", bumpSig)]

/-- A write of a place while an exclusive reference to it is still used later. -/
def writeWhileBorrowed : Fn where
  name := "writeWhileBorrowed"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.assign (.var 1) (.atom (.lit .u64 7))) <|
    .seq (.call (.fn "bump") bumpSig [.var 0]) <|
    .ret (.var 1)

#guard refuses writeWhileBorrowed "borrowed exclusively" [("bump", bumpSig)]

/-- A read of a place while an exclusive reference to it is still used later. -/
def readWhileBorrowed : Fn where
  name := "readWhileBorrowed"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .letIn .u64 (.atom (.var 1)) <|
    .seq (.call (.fn "bump") bumpSig [.var 1]) <|
    .ret (.var 0)

#guard refuses readWhileBorrowed "used while it is borrowed" [("bump", bumpSig)]

/-- Two fields of one structure borrowed exclusively at once. -/
def twoFields : Fn where
  name := "twoFields"
  sig := ⟨[], .u64⟩
  body :=
    -- p is 0
    .letIn (.pair .u64 .u64) (.mk (.pair .u64 .u64) [.lit .u64 1, .lit .u64 2]) <|
    -- a is 0, p 1
    .letIn (.ref true .u64) (.borrow true (.field (.var 0) 0)) <|
    -- b is 0, a 1, p 2
    .letIn (.ref true .u64) (.borrow true (.field (.var 1) 1)) <|
    .seq (.call (.fn "bump") bumpSig [.var 1]) <|
    .seq (.call (.fn "bump") bumpSig [.var 0]) <|
    .read (.field (.var 2) 0)

#guard accepts twoFields [("bump", bumpSig)]

/-- One exclusive reference passed twice to one call. -/
def sameRefTwice : Fn where
  name := "sameRefTwice"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.call (.fn "swap") ⟨[.ref true .u64, .ref true .u64], .unit⟩ [.var 0, .var 0]) <|
    .ret (.var 1)

#guard refuses sameRefTwice "passed twice" [("swap", ⟨[.ref true .u64, .ref true .u64], .unit⟩)]

/-- A copy of an exclusive reference passed to one call together with the original. -/
def copiedRef : Fn where
  name := "copiedRef"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .letIn (.ref true .u64) (.atom (.var 0)) <|
    .seq (.call (.fn "swap") ⟨[.ref true .u64, .ref true .u64], .unit⟩ [.var 1, .var 0]) <|
    .ret (.var 2)

#guard refuses copiedRef "borrowed exclusively"
  [("swap", ⟨[.ref true .u64, .ref true .u64], .unit⟩)]

/-! ## Assignment and types -/

/-- An assignment to a parameter. -/
def assignParam : Fn where
  name := "assignParam"
  sig := ⟨[.u64], .u64⟩
  body := .seq (.assign (.var 0) (.atom (.lit .u64 1))) (.ret (.var 0))

#guard refuses assignParam "not a `let mut` variable"

/-- A `break` outside a loop. -/
def breakOutside : Fn where
  name := "breakOutside"
  sig := ⟨[], .unit⟩
  body := .brk

#guard refuses breakOutside "`break` outside a loop"

/-- An addition of a word and a byte. -/
def mixedAdd : Fn where
  name := "mixedAdd"
  sig := ⟨[.u64, .u8], .u64⟩
  body := .bin .addW .u64 (.var 1) (.var 0)

#guard refuses mixedAdd "expected"

/-- A structure of two words passed by value. -/
def widePair : Fn where
  name := "widePair"
  sig := ⟨[.pair .u64 .u64], .u64⟩
  body := .read (.field (.var 0) 0)

#guard refuses widePair "pass it by reference"

/-- `fill (s : &mut [UInt64]) : Unit`, which writes through an exclusive slice parameter and
through an exclusive slice of it. -/
def fill : Fn where
  name := "fill"
  sig := ⟨[.slice true .u64], .unit⟩
  body :=
    .seq (.assign (.index (.var 0) (.lit .usize 0)) (.atom (.lit .u64 1))) <|
    .letIn (.slice true .u64) (.slice true (.var 0) (.lit .usize 0) (.lit .usize 1)) <|
    .assign (.index (.var 0) (.lit .usize 0)) (.atom (.lit .u64 2))

#guard accepts fill

/-- A write through a shared slice of a local array. -/
def writeShared : Fn where
  name := "writeShared"
  sig := ⟨[], .u64⟩
  body :=
    .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 1, .lit .u64 2]) <|
    .letIn (.slice false .u64) (.slice false (.var 0) (.lit .usize 0) (.lit .usize 2)) <|
    .seq (.assign (.index (.var 0) (.lit .usize 0)) (.atom (.lit .u64 9)))
      (.read (.index (.var 1) (.lit .usize 0)))

#guard refuses writeShared "not a `let mut` variable"

/-- An exclusive slice of a shared slice parameter. -/
def sliceShared : Fn where
  name := "sliceShared"
  sig := ⟨[.slice false .u64], .unit⟩
  body :=
    .letIn (.slice true .u64) (.slice true (.var 0) (.lit .usize 0) (.lit .usize 1)) (.atom .unit)

#guard refuses sliceShared "an exclusive slice of a shared slice"

/-! ## Linearity -/

/-- `addOr`, which takes apart the linear `Result` of a checked addition. -/
def addOr : Fn where
  name := "addOr"
  sig := ⟨[.u64, .u64], .u64⟩
  body :=
    .letIn (.result .unit .u64) (.checked .add .u64 (.var 1) (.var 0)) <|
    .matchEnum (.var 0) (.ofList [.atom (.var 0), .atom (.lit .u64 0)])

#guard accepts addOr

/-- A checked addition whose `Result` is never used. -/
def dropResult : Fn where
  name := "dropResult"
  sig := ⟨[.u64, .u64], .u64⟩
  body :=
    .letIn (.result .unit .u64) (.checked .add .u64 (.var 1) (.var 0)) <|
    .atom (.lit .u64 0)

#guard refuses dropResult "not used before the end of its scope"

/-- A key, a byte declared linear, which fits in a word and so may be passed by value. -/
def keyTy : Ty := .struct (.cons .u8 .nil) true

/-- A linear key parameter moved into a local and then returned as well. -/
def useTwice : Fn where
  name := "useTwice"
  sig := ⟨[keyTy], keyTy⟩
  body := .letIn keyTy (.atom (.var 0)) (.ret (.var 1))

#guard refuses useTwice "used after it was moved"

/-- A linear key returned on one branch and left unused on the other. -/
def oneBranch : Fn where
  name := "oneBranch"
  sig := ⟨[.bool, keyTy], keyTy⟩
  body := .ite (.var 1) (.ret (.var 0))
    (.letIn keyTy (.mk keyTy [.lit .u8 0]) (.ret (.var 0)))

#guard refuses oneBranch "is not used before `return`"

/-- A linear variable moved and then assigned again before it is returned. -/
def moveAndRefill : Fn where
  name := "moveAndRefill"
  sig := ⟨[.u8], .result .unit .u8⟩
  body :=
    -- r is 0, x 1
    .letIn (.result .unit .u8) (.ctor (.result .unit .u8) 0 (.var 0)) <|
    -- s is 0, r 1
    .letIn (.result .unit .u8) (.atom (.var 0)) <|
    .seq (.assign (.var 1) (.ctor (.result .unit .u8) 1 .unit)) <|
    .matchEnum (.var 0) (.ofList [.seq (.atom (.var 0)) (.ret (.var 2)),
      .ret (.var 2)])

#guard accepts moveAndRefill

end Millipede.Tests.FrontCheck
