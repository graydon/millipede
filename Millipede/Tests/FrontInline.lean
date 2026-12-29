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

The suite catches seeded bugs. Binding the parameters without `shiftAtom` in `Inline.bindParams`
makes the test of `addBoth` fail, because its second argument then names the first parameter's
binding, and leaving out the write-back of `Inline.writeBacks` makes the test of `twice` fail,
because `bump`'s increments then stay in their copies. Handing `Inline.visible` the module's
earlier functions without keeping only those marked `inline` makes its test fail, and so does
dropping the test of the callee's name from `Inline.callees`. The premises of `Inline.Statement`
for `addBoth` are checked in a context where only `sub2`, the one `inline` function it calls,
means its body.

The last tests show that the substitute keeps a call's meaning when the call is passed two
exclusive references to one place. `writeTwo` writes 1 through its first reference and 2 through
its second and returns the value behind the first, so a call of it with two references to one
place returns 1, because each parameter has its own copy, and so does the inlined body.
`fromPair` makes such a call by reading one reference out of a double borrow's pair twice, and
`repoint` by assigning a new borrow to a reference variable. The checks refuse both, but the
inliner does not rely on them.

The tests of `setSecond`, whose first parameter is an exclusive slice, show that the substitute
passes the caller's slice through: inlined into `useSlice`, it writes the caller's array and
leaves no call, and from a state it ends as the call does, failing as the call fails when an
index is out of the slice's range. Binding the slice parameter at the copy's level rather than
the argument's in `Inline.bindParams` makes the substitute index the unit it binds there, so it
fails where the call ends.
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

-- the inliner is handed the module's earlier functions marked `inline` and no other body
#guard (Inline.visible [] [sub2, addBoth, bump]).map (·.name) == ["sub2", "bump"]
-- a call of a function later in the module stays a call
#guard
  let m : Module := { name := "m", fns := [addBoth, sub2, bump, twice], imports := [] }
  (Inline.module [] m).fns.map (·.body.callees) == [["sub2"], [], [], []]

/-- Whether the substitute for a call of `g` with `args` ends from a state as the call does, with
the same signal, cells and world, which is what `Inline.Call.Statement` claims. -/
def substituteRunsAsCall (g : Fn) (args : List Atom) (st : State) : Bool :=
  match (Exp.call (.fn g.name) g.sig args).eval ctx st,
      (Inline.substituteFn g args).bind fun e => e.eval ctx st with
  | some call, some sub =>
    call.signal == sub.signal && call.state.cells == sub.state.cells &&
      call.state.world == sub.state.world
  | _, _ => false

-- the claim on `bump` called with a reference to a cell holding 40, below a cell holding 7, and
-- on `sub2` called with two words
#guard substituteRunsAsCall bump [.var 0]
  { cells := [.ref ⟨1, []⟩, .u64 40, .u64 7], world := [], steps := 0 }
#guard substituteRunsAsCall sub2 [.var 1, .var 0]
  { cells := [.u64 3, .u64 10], world := [], steps := 5 }

-- the premises of `Inline.Statement` for `twice` name only `bump`, the inline function it calls
#guard (Inline.callees [bump, sub2, addBoth, twice] twice).map (·.name) == ["bump"]

/-- The context in which only `sub2` means its body, which is all the premises of
`Inline.Statement` for `addBoth` ask. -/
def sub2Ctx : Ctx :=
  { ctx with env := fun sym => if sym = "sub2" then ctx.env sym else fun _ _ => none }

#guard (Inline.callees [bump, sub2] addBoth).map (·.name) == ["sub2"]
#guard
  let inlined : Fn := { addBoth with body := Inline.inlineExp [bump, sub2] addBoth.body }
  (inlined.meaning sub2Ctx [.u64 10, .u64 3] []).map (·.result) == some (.u64 7) &&
    (addBoth.meaning sub2Ctx [.u64 10, .u64 3] []).map (·.result) == some (.u64 7)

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

-- inlining keeps the result 1 of both functions, which the checks refuse
#guard [fromPair, repoint].all fun f =>
  aliasResult f false == some (.u64 1) && aliasResult f true == some (.u64 1)
#guard (Check.fn .w64 [(writeTwo.name, writeTwo.sig)] fromPair).toOption.isSome &&
  (Borrow.fn .w64 fromPair).toOption.isNone
#guard (Check.fn .w64 [(writeTwo.name, writeTwo.sig)] repoint).toOption.isNone

/-- `Arr UInt64 1`, an array that fits a word and so may be passed by value. -/
def arr1 : Ty := .arr .u64 1

/-- `pick (a x : Arr UInt64 1) : UInt64 := x[0]`, marked inline. -/
def pick : Fn where
  name := "pick"
  sig := ⟨[arr1, arr1], .u64⟩
  inline := true
  body := .read (.index (.var 0) (.lit .usize 0))

/-- `pickLast (y z x : Arr UInt64 1) : UInt64 := pick z x`. -/
def pickLast : Fn where
  name := "pickLast"
  sig := ⟨[arr1, arr1, arr1], .u64⟩
  body := .call (.fn "pick") pick.sig [.var 1, .var 0]

/-- The context in which `pick` means its body. -/
def pickCtx : Ctx :=
  { aliasCtx with env := fun sym => if sym = "pick" then pick.meaning aliasCtx else fun _ _ => none }

/-- The result of `pickLast` before or after inlining `pick`, when its last argument is a slice
of the cell at level 0 rather than an array. -/
def pickResult (inlined : Bool) : Option Val :=
  let body := if inlined then Inline.inlineExp [pick] pickLast.body else pickLast.body
  (({ pickLast with body } : Fn).meaning pickCtx
    [.agg [.u64 5], .agg [.u64 7], .slice ⟨0, []⟩ 0 1] []).map (·.result)

-- an argument of an array type that holds a slice makes `pick` index the cell at level 0, which
-- is its own copy of `z` in its call and `pickLast`'s `y` in the substitute, so inlining changes
-- the result although the checks accept both functions; `Inline.Statement` therefore asks the
-- arguments to hold no reference
#guard pickResult false == some (.u64 7) && pickResult true == some (.u64 5)
#guard (Check.fn .w64 [(pick.name, pick.sig)] pickLast).toOption.isSome &&
  (Borrow.fn .w64 pickLast).toOption.isSome && (Check.fn .w64 [] pick).toOption.isSome &&
  (Borrow.fn .w64 pick).toOption.isSome

/-- `sink (p : &mut UInt64) : Unit`, which ignores its reference. -/
def sink : Fn where
  name := "sink"
  sig := ⟨[.ref true .u64], .unit⟩
  body := .atom .unit

/-- A function that copies its array argument `y` into `z`, borrows two locals as a pair, writes
`z[0]`, and passes the pair's first reference to `sink`. -/
def clobber : Fn where
  name := "clobber"
  sig := ⟨[arr1], .unit⟩
  body :=
    .letIn arr1 (.read (.var 0)) <|
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn (.pair (.ref true .u64) (.ref true .u64)) (.borrow2 (.var 1) (.var 0)) <|
    .seq (.assign (.index (.var 3) (.lit .usize 0)) (.atom (.lit .u64 5))) <|
    .letIn (.ref true .u64) (.read (.field (.var 0) 0)) <|
    .call (.fn "sink") sink.sig [.var 0]

-- when `y` is a slice of the pair's cell, the write to `z[0]` replaces the pair's first reference
-- by 5, which `clobber` then passes to `sink` for its reference parameter, so
-- `Borrow.NoAlias.callArgs` asks the arguments to hold no reference
#guard (Check.fn .w64 [(sink.name, sink.sig)] clobber).toOption.isSome &&
  (Borrow.fn .w64 clobber).toOption.isSome
#guard (Borrow.NoAlias.fnVisits aliasCtx clobber [.slice ⟨4, []⟩ 0 1] []).filterMap
    (fun visit => match visit.exp with
      | .call _ _ args => args.mapM (Atom.eval .w64 visit.state.cells)
      | _ => none) == [[.u64 5]]

/-- `setSecond (s : &mut [UInt64]) (p : &mut UInt64) (x : UInt64) : USize`, marked inline, which
writes `x` to `s[1]` and `s[0]` through `p` and returns the length of `s`. -/
def setSecond : Fn where
  name := "setSecond"
  sig := ⟨[.slice true .u64, .ref true .u64, .u64], .usize⟩
  inline := true
  body :=
    .seq (.assign (.index (.var 2) (.lit .usize 1)) (.atom (.var 0))) <|
    .seq (.assign (.deref (.var 1)) (.read (.index (.var 2) (.lit .usize 0)))) <|
    .len (.var 2)

/-- A function that slices the middle two elements of an array of four, calls `setSecond` with
that slice, a reference to a local and 9, and returns the sum of the array's third element and
the local. -/
def useSlice : Fn where
  name := "useSlice"
  sig := ⟨[], .u64⟩
  body :=
    .letIn (.arr .u64 4) (.mk (.arr .u64 4) [.lit .u64 1, .lit .u64 2, .lit .u64 3, .lit .u64 4]) <|
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn (.slice true .u64) (.slice true (.var 1) (.lit .usize 1) (.lit .usize 3)) <|
    .letIn (.ref true .u64) (.borrow true (.var 1)) <|
    .letIn .usize (.call (.fn "setSecond") setSecond.sig [.var 1, .var 0, .lit .u64 9]) <|
    .letIn .u64 (.read (.index (.var 4) (.lit .usize 2))) <|
    .bin .add .u64 (.var 0) (.var 4)

/-- The context in which `setSecond` means its body. -/
def sliceCtx : Ctx :=
  { aliasCtx with
    env := fun sym => if sym = "setSecond" then setSecond.meaning aliasCtx else fun _ _ => none }

/-- The result of `useSlice` before or after inlining `setSecond`. -/
def sliceResult (inlined : Bool) : Option Val :=
  let body := if inlined then Inline.inlineExp [setSecond] useSlice.body else useSlice.body
  (({ useSlice with body } : Fn).meaning sliceCtx [] []).map (·.result)

-- the substitute passes the caller's slice through: it writes the array's third element and
-- reads its second, and the inlined `useSlice` calls nothing
#guard sliceResult false == some (.u64 11) && sliceResult true == some (.u64 11)
#guard (Inline.inlineExp [setSecond] useSlice.body).callees == []
#guard (Check.fn .w64 [] setSecond).toOption.isSome &&
  (Check.fn .w64 [(setSecond.name, setSecond.sig)] useSlice).toOption.isSome &&
  (Borrow.fn .w64 useSlice).toOption.isSome

/-- The ends of a call of `g` and of its substitute from a state, in the context `sliceCtx`. -/
def sliceEnds (g : Fn) (args : List Atom) (st : State) :
    Option (Signal × List Val × World) × Option (Signal × List Val × World) :=
  let finish := Option.map fun (out : Outcome) => (out.signal, out.state.cells, out.state.world)
  (finish ((Exp.call (.fn g.name) g.sig args).eval sliceCtx st),
    finish ((Inline.substituteFn g args).bind fun e => e.eval sliceCtx st))

/-- A state holding the array `[1, 2, 3, 4]` at level 0, a word at level 1, a slice of the array
from `start` of length `len`, a reference to the word, and 9. -/
def sliceState (start len : Nat) : State :=
  { cells := [.u64 9, .ref ⟨1, []⟩, .slice ⟨0, []⟩ start len, .u64 0,
      .agg [.u64 1, .u64 2, .u64 3, .u64 4]], world := [], steps := 0 }

-- the claim on `setSecond` called with a slice of the array, which ends as the call does, and
-- with a slice too short for the index 1, where both the call and the substitute fail
#guard
  let ends := sliceEnds setSecond [.var 2, .var 1, .var 0] (sliceState 1 2)
  ends.1.isSome && ends.1 == ends.2
#guard sliceEnds setSecond [.var 2, .var 1, .var 0] (sliceState 3 1) == (none, none)

-- a shared slice, a slice after a reference and a second slice are refused
#guard [(⟨[.slice false .u64], .unit⟩ : Sig), ⟨[.ref true .u64, .slice true .u64], .unit⟩,
    ⟨[.slice true .u64, .slice true .u64], .unit⟩].map
      (fun sig => Inline.refusal { setSecond with sig }) ==
  [some "a parameter is a shared slice",
    some "a slice parameter comes after a reference or slice parameter",
    some "a slice parameter comes after a reference or slice parameter"]

section AutoInline

/-- A Core term with `2 * depth` extra nodes wrapped around `body`. -/
def nestLets : Nat → Exp → Exp
  | 0, body => body
  | n + 1, body => .letIn .u64 (.atom (.var 0)) (nestLets n body)

def autoSmallPriv : Fn :=
  { name := "_private.Tests.0.autoSmallPriv", sig := ⟨[.u64], .u64⟩,
    body := nestLets 3 (.bin .add .u64 (.var 0) (.lit .u64 1)) }

def autoBoundaryPriv : Fn :=
  { name := "_private.Tests.0.autoBoundaryPriv", sig := ⟨[.u64], .unit⟩,
    body := nestLets 15 (.assign (.var 0) (.atom (.var 0))) }

def autoBigPriv : Fn :=
  { name := "_private.Tests.0.autoBigPriv", sig := ⟨[.u64], .u64⟩,
    body := nestLets 16 (.bin .add .u64 (.var 0) (.lit .u64 3)) }

def autoSmallPub : Fn :=
  { name := "autoSmallPub", sig := ⟨[.u64], .u64⟩,
    body := nestLets 3 (.bin .add .u64 (.var 0) (.lit .u64 2)) }

def autoEarlyPriv : Fn :=
  { name := "_private.Tests.0.autoEarlyPriv", sig := ⟨[.u64], .u64⟩,
    body := .seq (.ret (.lit .u64 0)) (.atom (.var 0)) }

def autoGenericPriv : Fn :=
  { name := "_private.Tests.0.autoGenericPriv", params := [.size "N"], sig := ⟨[.u64], .u64⟩,
    body := .atom (.var 0) }

def autoCaller : Fn :=
  { name := "autoCaller", sig := ⟨[.u64], .u64⟩,
    body :=
      .letIn .u64 (.call (.fn autoSmallPriv.name) autoSmallPriv.sig [.var 0]) <|
      .letIn .u64 (.call (.fn autoSmallPub.name) autoSmallPub.sig [.var 1]) <|
      .letIn .u64 (.call (.fn autoBigPriv.name) autoBigPriv.sig [.var 2]) <|
      .letIn .u64 (.bin .add .u64 (.var 1) (.var 0)) <|
      .bin .add .u64 (.var 3) (.var 0) }

-- `autoBoundaryPriv` sits at `autoInlineLimit` with 32 nodes, and `autoBigPriv` sits one node
-- above it with 33, so an off-by-one change from `≤` to `<` fails the first check and dropping
-- the node bound fails the second
#guard Inline.expNodes autoSmallPriv.body == 7 &&
  Inline.expNodes autoSmallPriv.body ≤ Inline.autoInlineLimit
#guard Inline.expNodes autoBoundaryPriv.body == Inline.autoInlineLimit
#guard Inline.expNodes autoBigPriv.body == Inline.autoInlineLimit + 1

-- only small, concrete, unrefused private functions pass `canInline`; dropping `isPrivateSym`
-- from `canInline` flips `autoSmallPub` to `true`, and loosening `autoInlineLimit` flips
-- `autoBigPriv` to `true`
#guard [autoSmallPriv, autoBoundaryPriv, autoBigPriv, autoSmallPub, autoEarlyPriv,
    autoGenericPriv].map Inline.canInline == [true, true, false, false, false, false]
#guard (Inline.visible [] [autoSmallPriv, autoBoundaryPriv, autoBigPriv, autoSmallPub,
    autoEarlyPriv, autoGenericPriv]).map (·.name) == [autoSmallPriv.name, autoBoundaryPriv.name]
#guard (Inline.callees [autoSmallPriv, autoBoundaryPriv, autoBigPriv, autoSmallPub] autoCaller).map
    (·.name) == [autoSmallPriv.name]

def autoModule : Core.Module :=
  { name := "AutoInline", imports := [],
    fns := [autoSmallPriv, autoSmallPub, autoBigPriv, autoCaller] }

#guard (Inline.module [] autoModule).fns.map (·.body.callees) ==
  [[], [], [], [autoSmallPub.name, autoBigPriv.name]]

-- inlining is bounded to `inlineDepth` (2) passes on the original bodies of `m.fns.take i`, so
-- two-hop chains inline completely while deeper chains stop at the bound
def autoChainMid : Fn :=
  { name := "_private.Tests.0.autoChainMid", sig := ⟨[.u64], .u64⟩,
    body := .call (.fn autoSmallPriv.name) autoSmallPriv.sig [.var 0] }

def autoChainTop : Fn :=
  { name := "_private.Tests.0.autoChainTop", sig := ⟨[.u64], .u64⟩,
    body := .call (.fn autoChainMid.name) autoChainMid.sig [.var 0] }

def autoChainDeep : Fn :=
  { name := "autoChainDeep", sig := ⟨[.u64], .u64⟩,
    body := .call (.fn autoChainTop.name) autoChainTop.sig [.var 0] }

def autoChainModule : Core.Module :=
  { name := "Chain", imports := [],
    fns := [autoSmallPriv, autoChainMid, autoChainTop, autoChainDeep] }

#guard (Inline.module [] autoChainModule).fns.map (·.body.callees) ==
  [[], [], [], [autoSmallPriv.name]]

def autoCtx : Ctx :=
  { aliasCtx with
    env := fun sym =>
      if sym = autoSmallPriv.name then autoSmallPriv.meaning aliasCtx
      else if sym = autoSmallPub.name then autoSmallPub.meaning aliasCtx
      else if sym = autoBigPriv.name then autoBigPriv.meaning aliasCtx
      else fun _ _ => none }

#guard
  let m := Inline.module [] autoModule
  match m.fns.find? (·.name == autoCaller.name) with
  | some after =>
    (autoCaller.meaning autoCtx [.u64 10] []).map (·.result) ==
      (after.meaning autoCtx [.u64 10] []).map (·.result) &&
    (after.meaning autoCtx [.u64 10] []).map (·.result) == some (.u64 36)
  | none => false

end AutoInline

end Millipede.Tests.FrontInline
