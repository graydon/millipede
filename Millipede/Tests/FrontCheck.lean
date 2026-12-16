module

public import Millipede.Compile.Borrow
meta import Millipede.Compile.Borrow
public import Millipede.Compile.LabelCheck
public meta import Millipede.Compile.LabelCheck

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


/-! ### LabelCheck -/

/-!
# Tests of Core's label check

Each function below is a Core term built by hand, so that a flow the elaborator would refuse
reaches Core's check, and each is checked at labels under which it leaks and at labels under which
it does not. The leaks are a secret returned as public, a write to a public place under a secret
branch, a return under a secret branch from a function with a public result, a secret written
through a reference into a public cell, a secret passed to a public parameter of an extern, an
extern called under a secret branch, a label variable returned at a public result, labels that
do not say which parameters are slices, and a slice cut at a secret bound. Deleting the check in
`Millipede/Compile/LabelCheck.lean` that refuses each makes its `#guard` fail. The accepted cases
show that a `let` takes a secret label when a secret is assigned to it, directly or through a
reference, that a generic identity is accepted at its variable, and that every slice's length is
public whatever its elements' label: a slice parameter's, a slice's of it, of an array bound by
`let` (even one assigned whole) or of an array behind a reference at public bounds, and the offset
in an extern's answer that a secret slice's length sets.
-/

namespace LabelCheckTests

open Millipede.Core
open Millipede.LabelCheck

/-- The secret label. -/
def secret : SigLabel := { secret := true }

/-- The public label. -/
def «public» : SigLabel := {}

/-- Labels of a function that does not reach the world. -/
def pure (params : List SigLabel) (result : SigLabel) (finals : List SigLabel := []) : FnLabels :=
  { params, finals, result, effectful := false }

/-- The labels of the extern `send`, whose parameter and result are public, of the extern `fill`,
which takes a secret slice and a public reference, of the extern `fillSecret`, which takes a
secret slice and a secret reference, and of the extern `zero`, which takes a secret slice. -/
def callees : Callee → Option FnLabels
  | .externC "send" => some { params := [«public»], result := «public» }
  | .externC "fill" =>
    some { params := [secret, «public»], result := «public», slices := [true, false] }
  | .externC "fillSecret" =>
    some { params := [secret, secret], result := «public», slices := [true, false] }
  | .externC "zero" => some { params := [secret], result := «public», slices := [true] }
  | _ => none

/-- Whether the check accepts `f` at labels `own`. -/
def accepts (f : Fn) (own : FnLabels) : Bool := (fnOk callees f own).toBool

/-- The `UInt64` literal `n`. -/
def lit (n : Nat) : Atom := .lit .u64 n

/-- `k`. -/
def ident : Fn := { name := "ident", sig := { params := [.u64], result := .u64 }, body := .atom (.var 0) }

#guard accepts ident (pure [secret] secret)
#guard !accepts ident (pure [secret] «public»)
#guard accepts ident { vars := 1, params := [{ vars := [0] }], result := { vars := [0] }, effectful := false }
#guard !accepts ident { vars := 1, params := [{ vars := [0] }], result := «public», effectful := false }

/-- `if k == 0 then out := 1`, with `k` and then `out : &mut UInt64`. -/
def implicit : Fn :=
  { name := "implicit", sig := { params := [.u64, .ref true .u64], result := .unit },
    body := .letIn .bool (.bin .eq .u64 (.var 1) (lit 0))
      (.ite (.var 0) (.assign (.deref (.var 1)) (.atom (lit 1))) (.atom .unit)) }

#guard accepts implicit (pure [«public», «public»] secret [«public»])
#guard !accepts implicit (pure [secret, «public»] secret [«public»])
#guard accepts implicit (pure [secret, secret] secret [secret])

/-- `if k == 0 then return 1; 2`. -/
def early : Fn :=
  { name := "early", sig := { params := [.u64], result := .u64 },
    body := .letIn .bool (.bin .eq .u64 (.var 0) (lit 0))
      (.seq (.ite (.var 0) (.ret (lit 1)) (.atom .unit)) (.atom (lit 2))) }

#guard accepts early (pure [«public»] «public»)
#guard !accepts early (pure [secret] «public»)
#guard accepts early (pure [secret] secret)

/-- `let mut acc := 0; acc := k; acc`. -/
def raised : Fn :=
  { name := "raised", sig := { params := [.u64], result := .u64 },
    body := .letIn .u64 (.atom (lit 0)) (.seq (.assign (.var 0) (.atom (.var 1))) (.atom (.var 0))) }

#guard accepts raised (pure [secret] secret)
#guard !accepts raised (pure [secret] «public»)

/-- `let mut st := 0; let r := &mut st; *r := k; return st`. -/
def through : Fn :=
  { name := "through", sig := { params := [.u64], result := .u64 },
    body := .letIn .u64 (.atom (lit 0)) (.letIn (.ref true .u64) (.borrow true (.var 0))
      (.seq (.assign (.deref (.var 0)) (.atom (.var 2))) (.ret (.var 1)))) }

#guard accepts through (pure [secret] secret)
#guard !accepts through (pure [secret] «public»)

/-- `send k`. -/
def sends : Fn :=
  { name := "sends", sig := { params := [.u64], result := .u64 },
    body := .call (.externC "send") { params := [.u64], result := .u64 } [.var 0] }

#guard accepts sends { params := [«public»], result := «public» }
#guard !accepts sends { params := [secret], result := «public» }

/-- `if k == 0 then send 1 else 0`. -/
def sendsIf : Fn :=
  { name := "sendsIf", sig := { params := [.u64], result := .u64 },
    body := .letIn .bool (.bin .eq .u64 (.var 0) (lit 0))
      (.ite (.var 0) (.call (.externC "send") { params := [.u64], result := .u64 } [lit 1])
        (.atom (lit 0))) }

#guard accepts sendsIf { params := [«public»], result := «public» }
#guard !accepts sendsIf { params := [secret], result := secret }

/-- `name buf out`, with `buf : &mut [UInt8]` and then `out : &mut UInt64`. The answer's bytes for
`out` come after as many as `buf` has, so `out`'s final value depends on `buf`'s length, which is
public. -/
def fills (name : String) : Fn :=
  { name := "fills", sig := { params := [.slice true (.scalar .u8), .ref true .u64], result := .unit },
    body := .seq (.call (.externC name)
      { params := [.slice true (.scalar .u8), .ref true .u64], result := .unit } [.var 1, .var 0])
      (.atom .unit) }

#guard accepts (fills "fillSecret")
  { params := [secret, secret], finals := [secret, secret], result := «public»,
    slices := [true, false] }
#guard accepts (fills "fill")
  { params := [secret, «public»], finals := [secret, «public»], result := «public»,
    slices := [true, false] }
-- labels that do not say which parameters are slices
#guard !accepts (fills "fill")
  { params := [secret, «public»], finals := [secret, «public»], result := «public» }

/-! ## Lengths of slices -/

/-- The labels of a function of a secret count and a slice of secret bytes, with a public result. -/
def countAndSlice : FnLabels := { pure [secret, secret] «public» with slices := [false, true] }

/-- `buf.len`, with `buf : &[UInt8]`: a slice parameter's length, public whatever its elements'
label. -/
def lenOf : Fn :=
  { name := "lenOf", sig := { params := [.slice false (.scalar .u8)], result := .usize },
    body := .len (.var 0) }

#guard accepts lenOf { params := [secret], result := «public», effectful := false, slices := [true] }

/-- `let s := &buf[lo...<hi]; s.len`, with `k : usize` and then `buf : &[UInt8]`, where each bound
is `k` or the literal 1. -/
def cutLen (lo hi : Atom) : Fn :=
  { name := "cutLen", sig := { params := [.usize, .slice false (.scalar .u8)], result := .usize },
    body := .letIn (.slice false (.scalar .u8)) (.slice false (.var 0) lo hi) (.len (.var 0)) }

-- at public bounds the cut is fixed and its length public; a slice is not cut at a secret count,
-- even when its length is not shown
#guard accepts (cutLen (.lit .usize 0) (.lit .usize 1)) countAndSlice
#guard !accepts (cutLen (.lit .usize 0) (.var 1)) countAndSlice
#guard !accepts (cutLen (.var 1) (.lit .usize 1)) countAndSlice
#guard !accepts (cutLen (.lit .usize 0) (.var 1)) { countAndSlice with result := secret }
#guard !accepts (cutLen (.lit .usize 0) (.var 1))
  { countAndSlice with params := [secret, «public»] }
-- at a public count it is cut, and its length is public
#guard accepts (cutLen (.lit .usize 0) (.var 1)) { countAndSlice with params := [«public», secret] }

/-- `let s := &mut buf[0...<hi]; zero s`, with `k : usize` and then `buf : &mut [UInt8]`. -/
def cutZero (hi : Atom) : Fn :=
  { name := "cutZero", sig := { params := [.usize, .slice true (.scalar .u8)], result := .unit },
    body := .letIn (.slice true (.scalar .u8)) (.slice true (.var 0) (.lit .usize 0) hi)
      (.call (.externC "zero") { params := [.slice true (.scalar .u8)], result := .unit }
        [.var 0]) }

-- `zero` sees the length of the slice it is passed, public at a public bound
#guard accepts (cutZero (.lit .usize 1)) { countAndSlice with finals := [secret] }
#guard !accepts (cutZero (.var 1)) { countAndSlice with finals := [secret] }

/-- `let r := &k; let s := &(*r)[0...<2]; zero s; s.len`, with `k : &Arr UInt8 2`: a slice
of a secret array behind a reference, cut at public bounds. -/
def refZero : Fn :=
  { name := "refZero", sig := { params := [.ref false (.arr (.scalar .u8) 2)], result := .usize },
    body := .letIn (.slice false (.scalar .u8)) (.slice false (.deref (.var 0)) (.lit .usize 0) (.lit .usize 2))
      (.seq (.call (.externC "zero") { params := [.slice false (.scalar .u8)], result := .unit }
        [.var 0]) (.len (.var 0))) }

#guard accepts refZero
  { params := [secret], result := «public», effectful := false, slices := [false] }

/-- `let buf := [k, 0]; let s := &mut buf[0...<hi]; zero s; tail`, with `k : UInt8`: a slice of
an array bound by `let`, which `tail` may assign whole. -/
def localZero (hi : Atom) (tail : Exp) : Fn :=
  { name := "localZero", sig := { params := [.scalar .u8], result := .unit },
    body := .letIn (.arr (.scalar .u8) 2) (.mk (.arr (.scalar .u8) 2) [.var 0, .lit .u8 0])
      (.letIn (.slice true (.scalar .u8)) (.slice true (.var 0) (.lit .usize 0) hi)
        (.seq (.call (.externC "zero") { params := [.slice true (.scalar .u8)], result := .unit }
          [.var 0]) tail)) }

/-- The labels of `localZero`, of a secret byte. -/
def localLabels : FnLabels := pure [secret] «public»

-- every slice of a secret array bound by `let` at public bounds passes to `zero` and has public
-- length, whether read, element-written, or assigned whole at the array's type
#guard accepts (localZero (.lit .usize 2) (.atom .unit)) localLabels
#guard accepts (localZero (.lit .usize 2) (.seq (.read (.index (.var 1) (.lit .usize 0))) (.atom .unit)))
  localLabels
#guard accepts (localZero (.lit .usize 2) (.assign (.index (.var 1) (.lit .usize 0)) (.atom (.var 2))))
  localLabels
#guard accepts (localZero (.lit .usize 2) (.assign (.var 1) (.mk (.arr (.scalar .u8) 2) [.var 2, .lit .u8 0])))
  localLabels
-- a slice is not cut at a secret bound
#guard !accepts (localZero (.var 1) (.atom .unit)) { localLabels with params := [secret] }

/-! ## The table of callees' labels -/

/-- A caller of `ident` that records `ident`'s labels as `recorded`. -/
def caller (recorded : FnLabels) : Fn :=
  { name := "caller", sig := { params := [.u64], result := .u64 },
    body := .call (.fn "ident") { params := [.u64], result := .u64 } [.var 0],
    labels := some { own := pure [«public»] «public», callees := [(.fn "ident", recorded)] } }

/-- A module of `ident`, labelled public, and a caller of it. -/
def tableModule (recorded : FnLabels) : Module :=
  { name := "table", imports := [],
    fns := [{ ident with labels := some { own := pure [«public»] «public», callees := [] } },
            caller recorded] }

-- the caller records what `ident` publishes, or a secret parameter it does not have
#guard (module [] (tableModule (pure [«public»] «public»))).toBool
#guard !(module [] (tableModule (pure [secret] secret))).toBool

end LabelCheckTests
