module

public import Millipede.Compile.Inline
public import Millipede.Compile.Lower
public import Millipede.Compile.FlatSem
meta import Millipede.Compile.Inline
meta import Millipede.Compile.Lower
meta import Millipede.Compile.FlatSem

/-!
# Tests of the inliner

The tests inline `bump`, which adds one through a `&mut` parameter, into `twice`, which calls it
twice, and check that the inlined `twice` has no call left, passes the checks, and has the same
meaning as the original in a context where `bump` means its body. They also lower the inlined
function and run it under the Flat semantics with no function to call. A function whose body
returns from inside a loop is not inlined.

The suite catches a seeded bug: binding the arguments without `shiftAtom` in `Inline.bindArgs`
makes the test of `addBoth` fail, because its second argument then names the first parameter's
binding.

The last tests show that `Inline.Statement` is false while the borrow checker accepts two
exclusive references to one place passed to one call. `writeTwo` writes 1 through its first
reference and 2 through its second and returns the value behind the first, so a call of it with
two references to one place returns 1, and the inlined body returns 2. The borrow checker accepts
such a call when one reference is read out of a double borrow's pair twice, which
`not_statement` turns into a proof that the statement is false, and when a reference variable is
assigned a new borrow, which creates no loan. Both tests fail once the borrow checker refuses
these functions, and `not_statement` then no longer compiles.
-/

namespace Millipede.Tests.FrontInline

open Millipede.Core

/-- `bump (p : &mut UInt64) : Unit`, marked inline. -/
def bump : Fn where
  name := "bump"
  sig := ⟨[.ref true .u64], .unit⟩
  inline := true
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- `twice (x : UInt64) : UInt64`, which calls `bump` twice on a local copy of `x`. -/
def twice : Fn where
  name := "twice"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .ret (.var 1)

/-- `sub2 (a b : UInt64) : UInt64 := a -% b`, marked inline, whose arguments must stay in
order. -/
def sub2 : Fn where
  name := "sub2"
  sig := ⟨[.u64, .u64], .u64⟩
  inline := true
  body := .bin .subW .u64 (.var 1) (.var 0)

/-- `addBoth (x y : UInt64) : UInt64 := sub2 x y`. -/
def addBoth : Fn where
  name := "addBoth"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .call (.fn "sub2") sub2.sig [.var 1, .var 0]

/-- The context in which `bump` and `sub2` mean their bodies. -/
def ctx : Ctx where
  width := .w64
  env := fun sym world args =>
    let base : Ctx := { width := .w64, env := fun _ _ _ => none, oracle := fun _ _ => ⟨0, []⟩ }
    if sym = "bump" then bump.meaning base world args
    else if sym = "sub2" then sub2.meaning base world args
    else none
  oracle := fun _ _ => ⟨0, []⟩

/-- `twice` with `bump` inlined. -/
def twiceInlined : Fn := { twice with body := Inline.inlineExp [bump] twice.body }

/-- The meaning of a function as its result, final values and world. -/
def meaningOf (f : Fn) (args : List Val) : Option (Val × List Val × World) :=
  (f.meaning ctx args []).map fun r => (r.result, r.finals, r.world)

-- the inlined body calls nothing
#guard Lower.stmtCallees ((Lower.lowerFn .w64 twiceInlined).toOption.get!.body) == []
#guard meaningOf twiceInlined [.u64 40] == meaningOf twice [.u64 40]
#guard meaningOf twiceInlined [.u64 40] == some (.u64 42, [], [])
#guard (Check.fn .w64 [] twiceInlined).toOption.isSome &&
  (Borrow.fn .w64 twiceInlined).toOption.isSome

-- the arguments of an inlined call are bound in order
#guard meaningOf { addBoth with body := Inline.inlineExp [sub2] addBoth.body } [.u64 10, .u64 3]
  == some (.u64 7, [], [])
#guard meaningOf addBoth [.u64 10, .u64 3] == some (.u64 7, [], [])

-- the lowered inlined `twice` gives 42 under the Flat semantics with no function to call
#guard
  match Lower.lowerFn .w64 twiceInlined with
  | .ok f =>
    let mem : Memory := { bytes := fun _ => 0, regions := [] }
    let fctx : Flat.Ctx 64 := { env := fun _ _ _ _ => none, oracle := fun _ _ => ⟨0, []⟩,
                                syscalls := .linux }
    match f.run fctx 1000 4096 [] [40] mem with
    | .returned r => r.outcome.results.map (·.toNat) == [42]
    | _ => false
  | .error _ => false

/-- A function that returns from inside a loop is called, not inlined. -/
def loopRet : Fn where
  name := "loopRet"
  sig := ⟨[], .u64⟩
  inline := true
  body := .seq (.loop .u64 (.lit .u64 0) (.lit .u64 3) 3 (.ret (.var 0))) (.ret (.lit .u64 9))

#guard Inline.substitute [loopRet] "loopRet" loopRet.sig [] |>.isNone

/-- `writeTwo (a b : &mut UInt64) : UInt64`, marked inline, which writes 1 through `a` and 2
through `b` and returns the value behind `a`. -/
def writeTwo : Fn where
  name := "writeTwo"
  sig := ⟨[.ref true .u64, .ref true .u64], .u64⟩
  inline := true
  body :=
    .seq (.assign (.deref (.var 1)) (.atom (.lit .u64 1))) <|
    .seq (.assign (.deref (.var 0)) (.atom (.lit .u64 2))) <|
    .read (.deref (.var 1))

/-- A function that reads the first reference of a double borrow's pair twice and passes both
copies to `writeTwo`. -/
def fromPair : Fn where
  name := "fromPair"
  sig := ⟨[], .u64⟩
  body :=
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn (.pair (.ref true .u64) (.ref true .u64)) (.borrow2 (.var 1) (.var 0)) <|
    .letIn (.ref true .u64) (.read (.field (.var 0) 0)) <|
    .letIn (.ref true .u64) (.read (.field (.var 1) 0)) <|
    .letIn .u64 (.call (.fn "writeTwo") writeTwo.sig [.var 1, .var 0]) <|
    .ret (.var 0)

/-- A function that points a reference at `y`, then assigns it a borrow of `x`, borrows `x`
again and passes both references to `writeTwo`. -/
def repoint : Fn where
  name := "repoint"
  sig := ⟨[], .u64⟩
  body :=
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.assign (.var 0) (.borrow true (.var 2))) <|
    .letIn (.ref true .u64) (.borrow true (.var 2)) <|
    .letIn .u64 (.call (.fn "writeTwo") writeTwo.sig [.var 0, .var 1]) <|
    .ret (.var 0)

/-- The context in which `writeTwo` means its body. -/
def aliasCtx : Ctx where
  width := .w64
  env := fun sym =>
    if sym = "writeTwo" then
      writeTwo.meaning { width := .w64, env := fun _ _ _ => none, oracle := fun _ _ => ⟨0, []⟩ }
    else fun _ _ => none
  oracle := fun _ _ => ⟨0, []⟩

/-- The result of a function with no parameters in `aliasCtx`, before or after inlining
`writeTwo`. -/
def aliasResult (f : Fn) (inlined : Bool) : Option Val :=
  let body := if inlined then Inline.inlineExp [writeTwo] f.body else f.body
  (({ f with body } : Fn).meaning aliasCtx [] []).map (·.result)

-- both functions pass the checks, and inlining changes their result from 1 to 2
#guard [fromPair, repoint].all fun f =>
  (Check.fn .w64 [(writeTwo.name, writeTwo.sig)] f).toOption.isSome &&
  (Borrow.fn .w64 f).toOption.isSome &&
  aliasResult f false == some (.u64 1) && aliasResult f true == some (.u64 2)

/-- `aliasCtx` gives `writeTwo` the meaning of its body, because the body calls nothing. -/
theorem aliasCtx_env : aliasCtx.env writeTwo.name = writeTwo.meaning aliasCtx := by
  funext args world
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> rfl

/-- `Inline.Statement` is false: `fromPair` and `writeTwo` pass the checks, and inlining
`writeTwo` into `fromPair` changes its result. -/
theorem not_statement : ¬ Inline.Statement := by
  intro statement
  have premises : Inline.Premises aliasCtx [(writeTwo.name, writeTwo.sig)] [writeTwo] fromPair :=
    { envMeans := by simp [aliasCtx_env]
      inlinableChecked := by simp only [List.mem_singleton, forall_eq]; exact ⟨rfl, rfl⟩
      fnChecked := ⟨rfl, rfl⟩ }
  -- both meanings compute, and the results 2 and 1 differ
  have := statement _ _ _ _ [] [] _ premises rfl
  revert this
  decide

end Millipede.Tests.FrontInline
