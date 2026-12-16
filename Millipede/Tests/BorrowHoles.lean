module

public import Millipede.Compile.BorrowSoundInv
meta import Millipede.Compile.BorrowSoundInv

/-!
# Tests of how references flow through the checks

Each test follows one way a reference value can flow in a function, and checks that the checks
refuse the function when two exclusive references to one place could reach a call, when a
reference could outlive the variable it points at, or when an assignment's place could move
while its right side runs. Most refused functions are accepted by a checker that misses that one
flow, and the accepted functions are the legitimate forms closest to them.

The last tests evaluate `Borrow.NoAlias.Statement` on the examples. A run of each refused
function that makes two exclusive references to one place, or a dangling reference, has a visit
that breaks the statement, and every visit of a run of each accepted function keeps it.

The suite catches seeded bugs, each of which makes one `#guard` fail:
- returning `[]` from `Borrow.readTargets` accepts `fromPair` and `pairCopy`;
- dropping `heldBy loans root` from `Borrow.borrowTargets` accepts `reborrow` and `sliceOfSlice`;
- returning `[]` for `.ite` in `Borrow.borrowExp` accepts `fromIf`;
- making `Borrow.escape` keep every place accepts `dangle` and `dangleArm`;
- dropping `Borrow.indexKept` from the `.assign` arm accepts `lateCall` and `lateBorrow`;
- dropping the test of `Lower.Ty.holdsRef` from the `.borrow2` arm of `Borrow.borrowExp` accepts
  `borrowRefs`;
- counting the arms of a `match` on numerals as binding a variable, in `Borrow.usedCases` and
  `Borrow.exclusiveRootsCases`, accepts `fromSwitchArm` and `lateBorrowArm`;
- dropping the test of `Lower.Ty.holdsRef` from the `.assign` arm of `Check.typeOf` accepts
  `repoint`;
- making `Borrow.accessArg` ignore the parameter's type accepts `sharedReborrow`;
- making `Borrow.readChecked` read with a shared access accepts `copyBehindShared`;
- pushing `.unit` for the payload in `Borrow.borrowArms` refuses `payloadField`;
- making `Borrow.NoAlias.Visit.sound` skip `apart` keeps the statement on every refused function
  but `dangleArm`, and skipping `pointsDown` keeps it on `dangle` and `dangleArm`.
-/

namespace Millipede.Tests.BorrowHoles

open Millipede.Core

/-- Run the type, linearity and borrow checks on one function, given the functions it may
call. -/
def checkOne (f : Fn) (callable : List (String × Sig)) : Except String Unit := do
  Check.fn .w64 callable f
  Borrow.fn .w64 f

/-- Whether the checks accept a function. -/
def accepts (f : Fn) (callable : List (String × Sig) := []) : Bool :=
  (checkOne f callable).toOption.isSome

/-- Whether the checks refuse a function with a message containing `fragment`. -/
def refuses (f : Fn) (fragment : String) (callable : List (String × Sig) := []) : Bool :=
  match checkOne f callable with
  | .ok () => false
  | .error msg => (msg.splitOn fragment).length > 1

/-- The signature of `writeTwo (a b : &mut UInt64) : UInt64`. -/
def twoSig : Sig := ⟨[.ref true .u64, .ref true .u64], .u64⟩

/-- The signature of `bump (p : &mut UInt64) : Unit`. -/
def bumpSig : Sig := ⟨[.ref true .u64], .unit⟩

/-- The signature of `twoSlices (a b : &mut [UInt64]) : Unit`. -/
def slicesSig : Sig := ⟨[.slice true .u64, .slice true .u64], .unit⟩

/-- The signature of `mix (a : &UInt64) (b : &mut UInt64) : UInt64`. -/
def mixSig : Sig := ⟨[.ref false .u64, .ref true .u64], .u64⟩

/-- The functions the tests call. -/
def callable : List (String × Sig) :=
  [("writeTwo", twoSig), ("bump", bumpSig), ("twoSlices", slicesSig), ("mix", mixSig)]

/-- A call of `writeTwo` on two variables, whose result is returned. -/
def callTwo (a b : Nat) : Exp := .call (.fn "writeTwo") twoSig [.var a, .var b]

/-- `let x := 0; let y := 0; body`, where `x` is variable 1 and `y` variable 0 in `body`. -/
def twoLocals (body : Exp) : Exp :=
  .letIn .u64 (.atom (.lit .u64 0)) (.letIn .u64 (.atom (.lit .u64 0)) body)

/-- A function of no parameters returning a word. -/
def fnOf (name : String) (body : Exp) : Fn := { name, sig := ⟨[], .u64⟩, body }

/-! ## Two exclusive references to one place -/

/-- A reference read twice out of a double borrow's pair, both copies passed to one call. -/
def fromPair : Fn := fnOf "fromPair" <| twoLocals <|
  .letIn (.pair (.ref true .u64) (.ref true .u64)) (.borrow2 (.var 1) (.var 0)) <|
  .letIn (.ref true .u64) (.read (.field (.var 0) 0)) <|
  .letIn (.ref true .u64) (.read (.field (.var 1) 0)) <|
  callTwo 1 0

#guard refuses fromPair "borrowed exclusively" callable

/-- The two references of a double borrow taken apart and passed to one call, which is the
legitimate form of `fromPair`. -/
def pairApart : Fn := fnOf "pairApart" <| twoLocals <|
  .letIn (.pair (.ref true .u64) (.ref true .u64)) (.borrow2 (.var 1) (.var 0)) <|
  .letIn (.ref true .u64) (.read (.field (.var 0) 0)) <|
  .letIn (.ref true .u64) (.read (.field (.var 1) 1)) <|
  callTwo 1 0

#guard accepts pairApart callable

/-- A double borrow's pair copied whole, with one reference read out of each copy. -/
def pairCopy : Fn := fnOf "pairCopy" <| twoLocals <|
  .letIn (.pair (.ref true .u64) (.ref true .u64)) (.borrow2 (.var 1) (.var 0)) <|
  .letIn (.pair (.ref true .u64) (.ref true .u64)) (.atom (.var 0)) <|
  .letIn (.ref true .u64) (.read (.field (.var 1) 0)) <|
  .letIn (.ref true .u64) (.read (.field (.var 1) 0)) <|
  callTwo 1 0

#guard refuses pairCopy "borrowed exclusively" callable

/-- A reference variable pointed at `y`, then assigned a borrow of `x`, passed to one call with
another borrow of `x`. -/
def repoint : Fn := fnOf "repoint" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 0)) <|
  .seq (.assign (.var 0) (.borrow true (.var 2))) <|
  .letIn (.ref true .u64) (.borrow true (.var 2)) <|
  callTwo 0 1

#guard refuses repoint "an assignment of a reference" callable

/-- The same assignment of a reference inside a loop, which would carry it to the next
iteration. -/
def repointLoop : Fn := fnOf "repointLoop" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 0)) <|
  .seq (.loop .u64 (.lit .u64 0) (.lit .u64 2) 2 (.assign (.var 1) (.borrow true (.var 3)))) <|
  .read (.deref (.var 0))

#guard refuses repointLoop "an assignment of a reference" callable

/-- A reborrow `&mut *r` passed to one call with a new borrow of the place `r` borrows. -/
def reborrow : Fn := fnOf "reborrow" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 1)) <|
  .letIn (.ref true .u64) (.borrow true (.deref (.var 0))) <|
  .letIn (.ref true .u64) (.borrow true (.var 3)) <|
  callTwo 1 0

#guard refuses reborrow "borrowed exclusively" callable

/-- A reborrow used and then the original reference, which is legitimate. -/
def reborrowThenOriginal : Fn := fnOf "reborrowThenOriginal" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 1)) <|
  .letIn (.ref true .u64) (.borrow true (.deref (.var 0))) <|
  .seq (.call (.fn "bump") bumpSig [.var 0]) <|
  .seq (.call (.fn "bump") bumpSig [.var 1]) <|
  .read (.var 3)

#guard accepts reborrowThenOriginal callable

/-- A slice of a slice of an array passed to one call with a new slice of the array. -/
def sliceOfSlice : Fn := fnOf "sliceOfSlice" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn (.slice true .u64) (.slice true (.var 0) (.lit .usize 0) (.lit .usize 2)) <|
  .letIn (.slice true .u64) (.slice true (.var 0) (.lit .usize 0) (.lit .usize 1)) <|
  .letIn (.slice true .u64) (.slice true (.var 2) (.lit .usize 0) (.lit .usize 1)) <|
  .seq (.call (.fn "twoSlices") slicesSig [.var 1, .var 0]) <|
  .ret (.lit .u64 0)

#guard refuses sliceOfSlice "borrowed exclusively" callable

/-- A shared reborrow `&*r` passed to one call with `r` itself, which is exclusive. -/
def sharedReborrow : Fn := fnOf "sharedReborrow" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 1)) <|
  .letIn (.ref false .u64) (.borrow false (.deref (.var 0))) <|
  .call (.fn "mix") mixSig [.var 0, .var 1]

#guard refuses sharedReborrow "borrowed" callable

/-- An exclusive reference copied while a shared reborrow of it is live, the copy and the
reborrow passed to one call. -/
def copyBehindShared : Fn := fnOf "copyBehindShared" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 1)) <|
  .letIn (.ref false .u64) (.borrow false (.deref (.var 0))) <|
  .letIn (.ref true .u64) (.atom (.var 1)) <|
  .call (.fn "mix") mixSig [.var 1, .var 0]

#guard refuses copyBehindShared "borrowed" callable

/-- A shared reborrow used, then the exclusive original passed alone, which is legitimate. -/
def sharedThenOriginal : Fn := fnOf "sharedThenOriginal" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 1)) <|
  .letIn (.ref false .u64) (.borrow false (.deref (.var 0))) <|
  .letIn .u64 (.read (.deref (.var 0))) <|
  .seq (.call (.fn "bump") bumpSig [.var 2]) <|
  .read (.var 0)

#guard accepts sharedThenOriginal callable

/-- A reference bound to an `if` whose branches borrow `x`, passed to one call with another
borrow of `x`. -/
def fromIf : Fn := fnOf "fromIf" <| twoLocals <|
  .letIn (.ref true .u64) (.ite (.lit .bool 1) (.borrow true (.var 1)) (.borrow true (.var 0))) <|
  .letIn (.ref true .u64) (.borrow true (.var 2)) <|
  callTwo 1 0

#guard refuses fromIf "borrowed exclusively" callable

/-- An exclusive and a shared borrow of `x` passed to one call inside an arm of a `match` on
numerals, the only place where the exclusive one is used after the shared one is taken. -/
def fromSwitchArm : Fn := fnOf "fromSwitchArm" <|
  .letIn .u64 (.atom (.lit .u64 0)) <|
  .letIn (.ref true .u64) (.borrow true (.var 0)) <|
  .letIn (.ref false .u64) (.borrow false (.var 1)) <|
  .switch (.lit .u64 0) [0] (.ofList [.call (.fn "mix") mixSig [.var 0, .var 1]])
    (.atom (.lit .u64 0))

#guard refuses fromSwitchArm "borrowed exclusively" callable

/-- An enum of two constructors without payloads. -/
def twoTags : Ty := .enum (.cons .unit (.cons .unit .nil)) false

/-- A reference bound to a `match` whose arms borrow `x`, passed to one call with another
borrow of `x`. -/
def fromMatch : Fn := fnOf "fromMatch" <| twoLocals <|
  .letIn twoTags (.ctor twoTags 0 .unit) <|
  .letIn (.ref true .u64)
    (.matchEnum (.var 0) (.ofList [.borrow true (.var 3), .borrow true (.var 3)])) <|
  .letIn (.ref true .u64) (.borrow true (.var 3)) <|
  callTwo 1 0

#guard refuses fromMatch "borrowed exclusively" callable

/-- An enum whose one constructor carries a pair of words. -/
def wordPair : Ty := .enum (.cons (.pair .u64 .u64) .nil) false

/-- A `match` whose arm reads a field of its payload, which the arm sees with the payload's
type. -/
def payloadField : Fn := fnOf "payloadField" <|
  .letIn (.pair .u64 .u64) (.mk (.pair .u64 .u64) [.lit .u64 1, .lit .u64 2]) <|
  .letIn wordPair (.ctor wordPair 0 (.var 0)) <|
  .matchEnum (.var 0) (.ofList [.read (.field (.var 0) 1)])

#guard accepts payloadField

/-- A reference bound to a `let` whose value borrows `x` through an index computed in it, which
is how the elaborator writes `let r := &mut a[i + 1]`, passed to a call before `a` is read. -/
def nestedLet : Fn := fnOf "nestedLet" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn (.ref true .u64)
    (.letIn .usize (.atom (.lit .usize 1)) (.borrow true (.index (.var 1) (.var 0)))) <|
  .seq (.call (.fn "bump") bumpSig [.var 0]) <|
  .read (.index (.var 1) (.lit .usize 1))

#guard accepts nestedLet callable

/-- The same reference passed to one call with a borrow of the array's element. -/
def nestedLetTwice : Fn := fnOf "nestedLetTwice" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn (.ref true .u64)
    (.letIn .usize (.atom (.lit .usize 1)) (.borrow true (.index (.var 1) (.var 0)))) <|
  .letIn (.ref true .u64) (.borrow true (.index (.var 1) (.lit .usize 1))) <|
  callTwo 1 0

#guard refuses nestedLetTwice "borrowed exclusively" callable

/-- A pair of references built as a structure literal, which no value may hold. -/
def refPair : Fn := fnOf "refPair" <| twoLocals <|
  .letIn (.ref true .u64) (.borrow true (.var 1)) <|
  .letIn (.ref true .u64) (.borrow true (.var 1)) <|
  .letIn (.pair (.ref true .u64) (.ref true .u64))
    (.mk (.pair (.ref true .u64) (.ref true .u64)) [.var 1, .var 0]) <|
  .ret (.lit .u64 0)

#guard refuses refPair "holds a reference" callable

/-- A double borrow of the two references of a double borrow's pair, which would point at a
cell that holds references. -/
def borrowRefs : Fn := fnOf "borrowRefs" <| twoLocals <|
  .letIn (.pair (.ref true .u64) (.ref true .u64)) (.borrow2 (.var 1) (.var 0)) <|
  .seq (.borrow2 (.field (.var 0) 0) (.field (.var 0) 1)) <|
  .ret (.lit .u64 0)

#guard refuses borrowRefs "holds a reference" callable

/-- An array of references, which no value may hold. -/
def refArray : Fn := fnOf "refArray" <| twoLocals <|
  .letIn (.ref false .u64) (.borrow false (.var 1)) <|
  .letIn (.arr (.ref false .u64) 1) (.mk (.arr (.ref false .u64) 1) [.var 0]) <|
  .ret (.lit .u64 0)

#guard refuses refArray "may not hold" callable

/-- A call whose result is a reference, which no signature may have. -/
def refResult : Fn := fnOf "refResult" <|
  .letIn (.ref true .u64) (.call (.fn "give") ⟨[], .ref true .u64⟩ []) <|
  .ret (.lit .u64 0)

#guard refuses refResult "the result may not be or hold a reference"
  [("give", ⟨[], .ref true .u64⟩)]

/-! ## A reference that outlives its variable -/

/-- A reference to a variable of an inner `let`, read after that variable's scope ends. -/
def dangle : Fn where
  name := "dangle"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.ref false .u64) (.letIn .u64 (.atom (.lit .u64 5)) (.borrow false (.var 0))) <|
    .letIn .u64 (.read (.deref (.var 0))) <|
    .ret (.var 0)

#guard refuses dangle "outlives" callable

/-- A reference to the payload of a `match` arm, read after the arm. -/
def dangleArm : Fn := fnOf "dangleArm" <|
  .letIn (.enum (.cons .u64 .nil) false) (.ctor (.enum (.cons .u64 .nil) false) 0 (.lit .u64 5)) <|
  .letIn (.ref false .u64) (.matchEnum (.var 0) (.ofList [.borrow false (.var 0)])) <|
  .read (.deref (.var 0))

#guard refuses dangleArm "outlives" callable

/-- A reference assigned a borrow of a younger variable. -/
def dangleAssign : Fn := fnOf "dangleAssign" <| twoLocals <|
  .letIn (.ref false .u64) (.borrow false (.var 0)) <|
  .seq (.letIn .u64 (.atom (.lit .u64 5)) (.assign (.var 1) (.borrow false (.var 0)))) <|
  .read (.deref (.var 0))

#guard refuses dangleAssign "an assignment of a reference" callable

/-! ## An assignment whose place moves while its right side runs -/

/-- `a[i] := (i := 1; 5)`. -/
def late : Fn := fnOf "late" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn .usize (.atom (.lit .usize 0)) <|
  .seq (.assign (.index (.var 1) (.var 0))
          (.seq (.assign (.var 0) (.atom (.lit .usize 1))) (.atom (.lit .u64 5)))) <|
  .read (.index (.var 1) (.lit .usize 0))

#guard refuses late "inside the right side of an assignment" callable

/-- `let t := (x := 1; 2)`, an assignment inside the value of a `let`. -/
def assignInLet : Fn := fnOf "assignInLet" <|
  .letIn .u64 (.atom (.lit .u64 0)) <|
  .letIn .u64 (.seq (.assign (.var 0) (.atom (.lit .u64 1))) (.atom (.lit .u64 2))) <|
  .read (.var 1)

#guard refuses assignInLet "inside the value of a `let`" callable

/-- The signature of `bumpIndex (p : &mut usize) : Unit`. -/
def bumpIndexSig : Sig := ⟨[.ref true .usize], .unit⟩

/-- An index variable bumped through a reference by a call in the right side of the
assignment it indexes. -/
def lateCall : Fn := fnOf "lateCall" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn .usize (.atom (.lit .usize 0)) <|
  .letIn (.ref true .usize) (.borrow true (.var 0)) <|
  .seq (.assign (.index (.var 2) (.var 1))
          (.seq (.call (.fn "bumpIndex") bumpIndexSig [.var 0]) (.atom (.lit .u64 5)))) <|
  .read (.index (.var 2) (.lit .usize 0))

#guard refuses lateCall "indexes the assigned place" [("bumpIndex", bumpIndexSig)]

/-- A word bumped through a reference by a call in the right side of an assignment that it
does not index, which is legitimate. -/
def callBesideIndex : Fn := fnOf "callBesideIndex" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn .u64 (.atom (.lit .u64 0)) <|
  .letIn (.ref true .u64) (.borrow true (.var 0)) <|
  .letIn .usize (.atom (.lit .usize 0)) <|
  .seq (.assign (.index (.var 3) (.var 0))
          (.seq (.call (.fn "bump") bumpSig [.var 1]) (.atom (.lit .u64 5)))) <|
  .read (.index (.var 3) (.lit .usize 0))

#guard accepts callBesideIndex callable

/-- An index variable borrowed and bumped inside the right side of the assignment it
indexes. -/
def lateBorrow : Fn := fnOf "lateBorrow" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn .usize (.atom (.lit .usize 0)) <|
  .seq (.assign (.index (.var 1) (.var 0))
          (.letIn (.ref true .usize) (.borrow true (.var 0))
            (.seq (.call (.fn "bumpIndex") bumpIndexSig [.var 0]) (.atom (.lit .u64 5))))) <|
  .read (.index (.var 1) (.lit .usize 0))

#guard refuses lateBorrow "indexes the assigned place" [("bumpIndex", bumpIndexSig)]

/-- An index variable borrowed and bumped inside an arm of a `match` on numerals in the right
side of the assignment it indexes. -/
def lateBorrowArm : Fn := fnOf "lateBorrowArm" <|
  .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
  .letIn .usize (.atom (.lit .usize 0)) <|
  .seq (.assign (.index (.var 1) (.var 0))
          (.switch (.lit .u64 0) [0]
            (.ofList [.letIn (.ref true .usize) (.borrow true (.var 0))
              (.seq (.call (.fn "bumpIndex") bumpIndexSig [.var 0]) (.atom (.lit .u64 5)))])
            (.atom (.lit .u64 5)))) <|
  .read (.index (.var 1) (.lit .usize 0))

#guard refuses lateBorrowArm "indexes the assigned place" [("bumpIndex", bumpIndexSig)]

/-- `x := bump(&mut y); 5`, a call in the right side of an assignment that borrows another
variable, which is how the elaborator writes an argument borrowed with `&mut`. -/
def assignOfCall : Fn := fnOf "assignOfCall" <| twoLocals <|
  .seq (.assign (.var 1)
          (.letIn (.ref true .u64) (.borrow true (.var 0))
            (.seq (.call (.fn "bump") bumpSig [.var 0]) (.atom (.lit .u64 5))))) <|
  .read (.var 1)

#guard accepts assignOfCall callable

/-! ## The statement on the examples -/

/-- `writeTwo (a b : &mut UInt64) : UInt64`, which writes 1 through `a` and 2 through `b` and
returns the value behind `a`. -/
def writeTwo : Fn where
  name := "writeTwo"
  sig := twoSig
  body :=
    .seq (.assign (.deref (.var 1)) (.atom (.lit .u64 1))) <|
    .seq (.assign (.deref (.var 0)) (.atom (.lit .u64 2))) <|
    .read (.deref (.var 1))

/-- `bump (p : &mut UInt64) : Unit`, which adds one through `p`. -/
def bump : Fn where
  name := "bump"
  sig := bumpSig
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- `mix (a : &UInt64) (b : &mut UInt64) : UInt64`, which writes through `b` what `a` holds. -/
def mix : Fn where
  name := "mix"
  sig := mixSig
  body := .letIn .u64 (.read (.deref (.var 1))) (.assign (.deref (.var 1)) (.atom (.var 0)))

/-- The context in which `writeTwo`, `bump` and `mix` mean their bodies. -/
def runCtx : Ctx :=
  let base : Ctx := { width := .w64, env := fun _ _ _ => none, oracle := fun _ _ => ⟨0, []⟩ }
  { base with
    env := fun sym =>
      if sym = "writeTwo" then writeTwo.meaning base
      else if sym = "bump" then bump.meaning base
      else if sym = "mix" then mix.meaning base
      else fun _ _ => none }

/-- Whether every visit of a run of a function keeps the borrow checker's guarantee. -/
def keeps (f : Fn) (args : List Val := []) : Bool :=
  (Borrow.NoAlias.fnVisits runCtx f args []).all (·.sound .w64)

/-- Whether a run of a function finishes. -/
def finishes (f : Fn) (args : List Val := []) : Bool := (f.meaning runCtx args []).isSome

-- the refused functions break the statement: the calls are passed two references to one place,
-- and the reference of `dangle` and `dangleArm` points at a cell no older than its own
#guard [fromPair, pairCopy, repoint, reborrow, sliceOfSlice, fromIf, fromMatch,
  nestedLetTwice, dangleArm, sharedReborrow, copyBehindShared, fromSwitchArm].all (!keeps ·)
#guard !keeps dangle [.u64 7]
-- the accepted functions keep it, on runs that finish
#guard [pairApart, reborrowThenOriginal, sharedThenOriginal, nestedLet, callBesideIndex,
  assignOfCall, payloadField].all
  fun f => keeps f && finishes f

/-! ## The invariant on the examples -/

/-- Whether every visit of a run of a function is good, so that the invariant holds with the
checker's state at it and the checks accept its term in that state, and its outcome keeps the
invariant. `forget` changes the checker's state first, to show that the invariant depends on
it. -/
def allGood (f : Fn) (args : List Val := [])
    (forget : Borrow.NoAlias.Ghost → Borrow.NoAlias.Ghost := id) : Bool :=
  (Borrow.NoAlias.fnCVisits runCtx callable f args []).all fun cv =>
    let cv' := { cv with ghost := forget cv.ghost }
    cv'.good && cv'.postOk runCtx

/-- Two parameters reborrowed and passed to one call, which is legitimate. -/
def reborrowParams : Fn where
  name := "reborrowParams"
  sig := twoSig
  body :=
    .letIn (.ref true .u64) (.borrow true (.deref (.var 1))) <|
    .letIn (.ref true .u64) (.borrow true (.deref (.var 1))) <|
    callTwo 1 0

#guard accepts reborrowParams callable

-- every visit of the accepted functions is good and its outcome keeps the invariant, with or
-- without parameters, which is what `Borrow.NoAlias.Preserved` and `Borrow.NoAlias.keeps_all`
-- say of these runs
#guard [pairApart, reborrowThenOriginal, sharedThenOriginal, nestedLet, callBesideIndex,
  assignOfCall, payloadField].all (allGood ·)
#guard allGood reborrowParams [.u64 1, .u64 2] && allGood writeTwo [.u64 1, .u64 2] &&
  allGood bump [.u64 1] && allGood mix [.u64 1, .u64 2]
-- without the loans the invariant fails where a variable holds a reference into another's cell
#guard !allGood pairApart (forget := fun g => { g with loans := [] })
#guard !allGood reborrowThenOriginal (forget := fun g => { g with loans := [] })

/-! ## States that no run reaches

`Borrow.NoAlias.Keeps` asks a term to keep the invariant from every good visit, so the invariant
must refuse checker states that no run of a checked function reaches, at which a borrow, a
read, an enum `match` and a `let` would break it. Each test below builds such a state and shows
that its visit is not good, and that a weaker invariant, which drops one of the facts that
`Borrow.NoAlias.Ghost.inv` states, would accept it. -/

/-- A checker's state with variables of the types `tys`, innermost first, `base` target cells,
the loans `loans` and the variables at the levels `liveAfter` used later. -/
def ghostOf (tys : List Ty) (base : Nat) (loans : List Borrow.Loan) (liveAfter : List Nat) :
    Borrow.NoAlias.Ghost where
  ctx := { width := .w64, vars := tys.map (⟨·, .local⟩), result := .u64, inLoop := false,
           callable := [] }
  loans := loans
  liveAfter := liveAfter
  base := base

/-- Whether the visit of a term in a state with cells `cells` is good. -/
def goodAt (e : Exp) (g : Borrow.NoAlias.Ghost) (cells : List Val) : Bool :=
  Borrow.NoAlias.CVisit.good ⟨⟨e, { cells, world := [], steps := 0 }⟩, g⟩

/-- Whether the checks accept a term in a checker's state. -/
def checksAt (e : Exp) (g : Borrow.NoAlias.Ghost) : Bool :=
  (Check.typeOf g.ctx e).toOption.isSome &&
    (Borrow.borrowExp g.borrowCtx g.loans g.liveAfter e).toOption.isSome

/-- A structure of four words. -/
def four : Ty := .struct (.ofList [.u64, .u64, .u64, .u64]) false

/-- `h` holds `&mut (*x).2` but its loan names `(*x).3`, so a new `&mut (*x).2` is accepted and
overlaps it. The loan does not reach `h`'s reference through `x`'s, so the two are not linked. -/
def unlinked : Exp × Borrow.NoAlias.Ghost × List Val :=
  (.borrow true (.field (.deref (.var 1)) 2),
    ghostOf [.ref true .u64, .ref true four] 1 [⟨1, ⟨0, [.deref, .field 3], true⟩⟩] [1],
    [.ref ⟨0, [2]⟩, .ref ⟨0, []⟩, .agg [.u64 0, .u64 0, .u64 0, .u64 0]])

#guard checksAt unlinked.1 unlinked.2.1 && !goodAt unlinked.1 unlinked.2.1 unlinked.2.2
-- the same state is good when the loan names `(*x).2`, and then the checker refuses the borrow
#guard
  let g := { unlinked.2.1 with loans := [⟨1, ⟨0, [.deref, .field 2], true⟩⟩] }
  Borrow.NoAlias.Ghost.inv g [1] { cells := unlinked.2.2, world := [], steps := 0 } &&
    !checksAt unlinked.1 g

-- a structure whose word field holds a reference, read as a word: the cell does not have the
-- shape of its type
#guard
  let e : Exp := .read (.field (.var 0) 1)
  let g := ghostOf [.struct (.ofList [.ref true .u64, .u64]) false] 2 [] []
  checksAt e g && !goodAt e g [.agg [.ref ⟨0, []⟩, .ref ⟨1, []⟩], .u64 0, .u64 0]

-- an enum whose payload is an exclusive reference, matched while the enum stays live: the
-- payload's variable would hold the reference without a loan, and the enum's cell does not have
-- the shape of its type
#guard
  let e : Exp := .matchEnum (.var 0) (.ofList [.atom (.var 0)])
  let g := ghostOf [.enum (.ofList [.ref true .u64]) false] 1 [] [0]
  checksAt e g && !goodAt e g [.enum 0 (.ref ⟨0, []⟩), .u64 0]

-- a slice variable that holds an array: a copy of it bound by a `let` would be indexed in place,
-- and the reference to its element would outlive the `let`
#guard
  let e : Exp :=
    .letIn (.slice false .u64) (.read (.var 0)) (.borrow false (.index (.var 0) (.lit .usize 0)))
  let g := ghostOf [.slice false .u64] 0 [] []
  checksAt e g && !goodAt e g [.agg [.u64 0]]

-- an empty exclusive slice inside the array behind an exclusive reference, without a loan on the
-- reference: the two do not overlap, but they touch, and a new slice through the reference
-- overlaps the empty one
#guard
  let e : Exp := .slice true (.deref (.var 1)) (.lit .usize 0) (.lit .usize 3)
  let g := ghostOf [.slice true .u64, .ref true (.arr .u64 4)] 1 [] [1]
  let cells : List Val :=
    [.slice ⟨0, []⟩ 1 0, .ref ⟨0, []⟩, .agg [.u64 0, .u64 0, .u64 0, .u64 0]]
  checksAt e g && !goodAt e g cells &&
    !(Borrow.NoAlias.Span.overlaps ⟨⟨0, []⟩, some (1, 0)⟩ ⟨⟨0, []⟩, none⟩) &&
    Borrow.NoAlias.Span.overlaps ⟨⟨0, []⟩, some (1, 0)⟩ ⟨⟨0, []⟩, some (0, 3)⟩

-- a loan whose holder is not in scope, and one on a variable younger than its holder, beside a
-- loan that covers the reference
#guard
  let g := ghostOf [.u64, .u64] 0 [⟨2, ⟨0, [], true⟩⟩] []
  !Borrow.NoAlias.Ghost.inv g [] { cells := [.u64 0, .u64 0], world := [], steps := 0 }
#guard
  let g := ghostOf [.ref true .u64, .u64] 0 [⟨1, ⟨0, [], true⟩⟩, ⟨0, ⟨1, [], true⟩⟩] []
  !Borrow.NoAlias.Ghost.inv g [] { cells := [.ref ⟨0, []⟩, .u64 0], world := [], steps := 0 }

end Millipede.Tests.BorrowHoles


/-! ### BorrowHolesRandom -/

/-!
# Random programs through the borrow checker

A generator draws small functions that borrow, reborrow, slice, copy and pass references in
every way the checks allow, from a fixed sequence of seeds. Every function that the checks
accept is run, and every visit of its run must keep the guarantee, `Borrow.NoAlias.Visit.sound`,
be good in the sense of `Borrow.NoAlias.CVisit.good`, and have an outcome that keeps the
invariant, `CVisit.postOk`, which is what `Borrow.NoAlias.Preserved` and
`Borrow.NoAlias.keeps_all` say of the run.

The suite catches a seeded bug: with `Borrow.accessArg` passing every argument as a read, which
is the hole the borrow checker had, some accepted functions pass an exclusive reference and a
shared reborrow of it to one call, and the first `#guard` on the runs fails.
-/

namespace Millipede.Tests.BorrowHolesRandom

open Millipede.Core

/-- Run the type, linearity and borrow checks on one function, given the functions it may
call. -/
def checkOne (f : Fn) (callable : List (String × Sig)) : Except String Unit := do
  Check.fn .w64 callable f
  Borrow.fn .w64 f

/-- The state of the generator, a 64-bit linear congruential sequence. This is data. -/
structure R where
  s : Nat

/-- The next number below `n`, and the next state. -/
def R.next (r : R) (n : Nat) : Nat × R :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 2^64
  ((s / 65536) % (max n 1), ⟨s⟩)

/-- A computation that draws random numbers. -/
abbrev G := StateM R
instance : Inhabited Place := ⟨.var 0⟩
instance : Inhabited Val := ⟨.unit⟩

/-- A random number below `n`. -/
def pick (n : Nat) : G Nat := modifyGet fun r => r.next n

/-- A random element of a list. -/
def choose {α} [Inhabited α] (xs : List α) : G α := do
  let i ← pick xs.length
  return xs[i]!

/-- A pair of words. -/
def stru : Ty := .pair .u64 .u64
/-- An enum of two constructors without payloads. -/
def twoTags : Ty := .enum (.cons .unit (.cons .unit .nil)) false

/-- The places of a type without references that the variables of types `env` reach, with
their types. -/
def places (env : List Ty) : List (Place × Ty) :=
  (List.range env.length).flatMap fun i =>
    match env[i]! with
    | .scalar .u64 => [(.var i, .u64)]
    | .arr .u64 2 => [(.var i, .arr .u64 2), (.index (.var i) (.lit .usize 0), .u64),
        (.index (.var i) (.lit .usize 1), .u64)] ++
        ((List.range env.length).filterMap fun j =>
          if env[j]! == .usize then some (.index (.var i) (.var j), .u64) else none)
    | .struct (.cons .u64 (.cons .u64 .nil)) false =>
        [(.var i, stru), (.field (.var i) 0, .u64), (.field (.var i) 1, .u64)]
    | .ref _ t => [(.deref (.var i), t)] ++
        (match t with
         | .struct (.cons .u64 (.cons .u64 .nil)) false =>
           [(.field (.deref (.var i)) 0, .u64), (.field (.deref (.var i)) 1, .u64)]
         | .arr .u64 2 => [(.index (.deref (.var i)) (.lit .usize 0), .u64)]
         | _ => [])
    | .slice _ .u64 => [(.index (.var i) (.lit .usize 0), .u64)]
    | .struct (.cons (.ref true t) (.cons (.ref true u) .nil)) false =>
        [(.deref (.field (.var i) 0), t), (.deref (.field (.var i) 1), u)]
    | _ => []

/-- The variables that hold a reference or a slice. -/
def refVars (env : List Ty) : List Nat :=
  (List.range env.length).filter fun i =>
    match env[i]! with
    | .ref _ _ | .slice _ _ => true
    | _ => false

/-- A borrow of a random place. -/
def genBorrow (env : List Ty) : G (Option (Ty × Exp)) := do
  let ps := places env
  if ps.isEmpty then return none
  let (p, t) ← choose ps
  let e ← choose [true, false]
  return some (.ref e t, .borrow e p)

/-- A call of up to three reference and slice variables, to a callee named by its signature. -/
def genCall (env : List Ty) : G (Option Exp) := do
  let rs := refVars env
  if rs.isEmpty then return none
  let n ← pick 3
  let args ← if (← pick 2) = 0 then pure ((rs.take 2).reverse)
    else (List.range (n + 1)).mapM fun _ => choose rs
  let sig : Sig := ⟨args.map (env[·]!), .u64⟩
  return some (.call (.fn s!"f{args.length}{repr sig.params}") sig (args.map .var))

/-- A random value of a `let`, with its type: a word, an array, a pair, a borrow, a double
borrow, a slice, a copy of a reference, a reference read out of a pair, an `if`, a `match` or
a `let` of borrows, or a block that calls with a borrow. -/
def genBound (env : List Ty) : G (Option (Ty × Exp)) := do
  match ← pick 19 with
  | 16 | 17 | 18 => genBorrow env
  | 12 =>
    let cands := (List.range env.length).filter fun i => env[i]! == .arr .u64 2
    if cands.isEmpty then return none
    let i ← choose cands
    let e ← choose [true, false]
    return some (.ref e .u64, .letIn .usize (.atom (.lit .usize 1)) (.borrow e (.index (.var (i + 1)) (.var 0))))
  | 13 => return some (twoTags, .ctor twoTags (← pick 2) .unit)
  | 14 =>
    let cands := (List.range env.length).filter fun i => env[i]! == twoTags
    if cands.isEmpty then return none
    let i ← choose cands
    -- arms see one more variable
    match ← genBorrow (.unit :: env), ← genBorrow (.unit :: env) with
    | some (t, a), some (u, b) => if t == u then return some (t, .matchEnum (.var i) (.ofList [a, b])) else return none
    | _, _ => return none
  | 15 =>
    match ← genBorrow env with
    | some (t, b) =>
      match ← genCall (t :: env) with
      | some c => return some (.u64, .letIn t b (.seq c (.atom (.lit .u64 1))))
      | none => return none
    | none => return none
  | 0 => return some (.u64, .atom (.lit .u64 3))
  | 1 => return some (.arr .u64 2, .mk (.arr .u64 2) [.lit .u64 1, .lit .u64 2])
  | 2 => return some (stru, .mk stru [.lit .u64 1, .lit .u64 2])
  | 3 | 4 | 5 => genBorrow env
  | 6 => -- borrow2
    let ps := places env
    if ps.isEmpty then return none
    let (p, t) ← choose ps
    let (q, u) ← choose ps
    return some (.pair (.ref true t) (.ref true u), .borrow2 p q)
  | 7 => -- slice
    let cands := (List.range env.length).filter fun i =>
      match env[i]! with
        | .arr .u64 2 | .slice _ .u64 => true
        | _ => false
    if cands.isEmpty then return none
    let i ← choose cands
    let e ← choose [true, false]
    let lo ← pick 2
    return some (.slice e .u64, .slice e (.var i) (.lit .usize lo) (.lit .usize (lo + 1)))
  | 8 => -- copy a ref var
    let cands := (List.range env.length).filter fun i =>
      match env[i]! with
        | .ref .. | .slice .. => true
        | .struct (.cons (.ref true _) (.cons (.ref true _) .nil)) false => true
        | _ => false
    if cands.isEmpty then return none
    let i ← choose cands
    return some (env[i]!, .atom (.var i))
  | 9 => -- read a pair component
    let cands := (List.range env.length).filter fun i =>
      match env[i]! with
        | .struct (.cons (.ref true _) (.cons (.ref true _) .nil)) false => true
        | _ => false
    if cands.isEmpty then return none
    let i ← choose cands
    let k ← pick 2
    match env[i]! with
    | .struct (.cons a (.cons b .nil)) false =>
      return some (if k = 0 then a else b, .read (.field (.var i) k))
    | _ => return none
  | 10 => -- if
    match ← genBorrow env, ← genBorrow env with
    | some (t, a), some (u, b) => if t == u then return some (t, .ite (.lit .bool 1) a b) else return none
    | _, _ => return none
  | _ => return some (.usize, .atom (.lit .usize 1))

/-- A random statement: a call, an assignment or a read. -/
def genStmt0 (env : List Ty) : G (Option Exp) := do
  match ← pick 4 with
  | 0 | 1 => genCall env
  | 2 =>
    let ps := (places env).filter (·.2 == .u64)
    if ps.isEmpty then return none
    let (p, _) ← choose ps
    match ← pick 2 with
    | 0 => return some (.assign p (.atom (.lit .u64 7)))
    | _ =>
      match ← genBound env with
      | some (.u64, b) => return some (.assign p b)
      | _ => return none
  | _ =>
    let ps := places env
    if ps.isEmpty then return none
    let (p, _) ← choose ps
    return some (.read p)

/-- A random statement, inside a loop that may leave by `break` or `continue`, inside a `let`,
in both branches of an `if`, or alone. -/
def genStmt (env : List Ty) : G (Option Exp) := do
  match ← pick 6 with
  | 0 =>
    match ← genStmt0 (.usize :: env) with
    | some b =>
      let k ← pick 3
      let tail : Exp := if k = 0 then .brk else if k = 1 then .cont else .atom .unit
      return some (.loop .usize (.lit .usize 0) (.lit .usize 2) 2 (.seq b (.ite (.lit .bool 1) tail (.atom .unit))))
    | none => return none
  | 1 =>
    match ← genBound env with
    | some (t, b) =>
      match ← genStmt0 (t :: env) with
      | some st => return some (.letIn t b (.seq st (.atom .unit)))
      | none => return none
    | none => return none
  | 2 =>
    match ← genStmt0 env, ← genStmt0 env with
    | some a, some b => return some (.ite (.lit .bool 0) (.seq a (.atom .unit)) (.seq b (.atom .unit)))
    | _, _ => return none
  | _ => genStmt0 env

/-- A random body of `fuel` statements and `let`s, which ends with a call and `return`. -/
def genBody : List Ty → Nat → G Exp
  | env, 0 => do
    match ← genCall env with
    | some c => return .seq c (.ret (.lit .u64 0))
    | none => return .ret (.lit .u64 0)
  | env, fuel + 1 => do
    match ← pick 3 with
    | 0 =>
      match ← genStmt env with
      | some s => return .seq s (← genBody env fuel)
      | none => genBody env fuel
    | _ =>
      match ← genBound env with
      | some (t, b) => return .letIn t b (← genBody (t :: env) fuel)
      | none => genBody env fuel

mutual
/-- The callees of a term with their signatures. -/
partial def callsOf : Exp → List (String × Sig)
  | .call (.fn s) sig _ => [(s, sig)]
  | .letIn _ a b | .seq a b | .ite _ a b => callsOf a ++ callsOf b
  | .assign _ a | .loop _ _ _ _ a => callsOf a
  | .matchEnum _ arms => callsArms arms
  | .switch _ _ arms d => callsArms arms ++ callsOf d
  | _ => []
/-- The callees of a list of terms with their signatures. -/
partial def callsArms : ExpList → List (String × Sig)
  | .nil => []
  | .cons a r => callsOf a ++ callsArms r
end

/-- The environment in which each callee gives back the word 0 and the values it was passed for
its exclusive parameters. -/
def envOf (calls : List (String × Sig)) : Env := fun sym passed world =>
  match calls.lookup sym with
  | some sig =>
    let finals := (sig.params.zip passed).filterMap fun (t, v) => if t.isExclusive then some v else none
    some { result := .u64 0, finals, world }
  | none => none

/-- The context of the runs. -/
def runCtx (calls : List (String × Sig)) : Ctx :=
  { width := .w64, env := envOf calls, oracle := fun _ _ => ⟨0, []⟩ }

/-- The parameter types of the generated functions, each with an argument. -/
def paramChoices : List (Ty × Val) :=
  [(.ref true .u64, .u64 3), (.ref false .u64, .u64 4), (.slice true .u64, .agg [.u64 1, .u64 2]),
   (.slice false .u64, .agg [.u64 1, .u64 2]), (.ref true (.arr .u64 2), .agg [.u64 1, .u64 2]),
   (.u64, .u64 5), (.ref true stru, .agg [.u64 1, .u64 2])]

/-- A random function from a seed, with arguments for its parameters. -/
def genFn (seed fuel : Nat) : Fn × List Val :=
  let go : G (Fn × List Val) := do
    let n ← pick 4
    let ps ← (List.range n).mapM fun _ => choose paramChoices
    let body ← genBody (ps.map (·.1)).reverse fuel
    return ({ name := "t", sig := ⟨ps.map (·.1), .u64⟩, body }, ps.map (·.2))
  (go.run ⟨seed⟩).1


/-- Whether a generated function passes the checks, and if it does, whether every visit of its
run keeps the borrow checker's guarantee, is good and keeps the invariant. -/
def trial (seed : Nat) : Bool × Bool :=
  let (f, args) := genFn seed (5 + seed % 5)
  let calls := callsOf f.body
  match checkOne f calls with
  | .ok () =>
    (true, (Borrow.NoAlias.fnCVisits (runCtx calls) calls f args []).all fun cv =>
      cv.visit.sound .w64 && cv.good && cv.postOk (runCtx calls))
  | .error _ => (false, true)

/-- The trials of `count` seeds. -/
def trials (count : Nat) : List (Bool × Bool) :=
  (List.range count).map fun i => trial (i * 7919 + 13)

-- every run of a function that passes the checks keeps the guarantee and the invariant, and a
-- quarter of the functions pass them
#guard
  let ts := trials 1500
  ts.all (·.2) && ts.countP (·.1) > 300

end Millipede.Tests.BorrowHolesRandom
