module

public import Millipede.Compile.LowerSig
public import Millipede.Core.StackSig
public import Tests.LibProgram
meta import Millipede.Compile.LowerSig
meta import Millipede.Core.StackSig
meta import Tests.LibProgram

@[expose] public section

/-!
# Tests of the lowering of calls by signature

The body `twice x := sub (sub x 1) 1` of Tests/LibProgram.lean calls `sub` twice by signature.
Lowered into the table form with the target `sub` under the convention of its types, both calls
name one function of the table, which is `importFn` of `sub` with an empty body, and the code
holds two calls of it. The stack bound of `twice` counts the stack that a stack environment gives
`sub`. The function made from `sub`'s own body returns its result as the convention says: in a
word under the convention of its types, and through the result address under a convention that
returns through memory. A function whose body borrows its word parameter receives the word in its
slot and stores it to its own bytes at entry.

A seeded bug lowers the body with no targets, so each call names the default target, whose symbol
is empty, and the check of the table's functions fails. In a module that compiles `sub` and calls
it from `twice`, `resolveOwn` sends both calls to the compiled `sub` and drops the empty callee, so
the table names `sub` once; the seeded bug skips it and the table names `sub` twice.
-/

namespace Millipede.Tests.LowerSig

open Millipede Flat Tests.LibProgram

/-- The target `sub`, under the convention of its types. -/
def subTarget : CallTarget := ⟨"sub", SigConv.ofTypes [.u64, .u64] .u64⟩

/-- The number of calls in a statement of the table form. -/
def calls : Tab.Stmt → Nat
  | .seq a b | .ite _ a b | .while a _ b => calls a + calls b
  | .call _ _ _ => 1
  | _ => 0

/-- `twice`'s body lowered into the table form with the targets `targets`, from an empty table. -/
def lowered (targets : List CallTarget) : Tab.Stmt × LSt :=
  lowerTA [] twiceBody twiceBody.sbt .none ⟨[.own 0], 16, 8⟩ (slotsIn [.own 0]) targets ⟨⟨#[], ∅⟩, ∅⟩

/-- The table holds exactly the function of `sub` and the code calls it twice. -/
def ok (targets : List CallTarget) : Bool :=
  let r := lowered targets
  r.2.t.fns.toList == [importFn subTarget [.u64, .u64] .u64] && calls r.1 == 2

#guard ok [subTarget]
-- the seeded bug: without targets the calls name the default symbol
#guard !ok []

/-- The function `sub` of the module made from its body under the convention `c`, from an empty
table. -/
def subFn (c : SigConv) : Option Tab.Fn :=
  let r := addFnSig [] [] ⟨"sub", c⟩ subBody ⟨⟨#[], ∅⟩, ∅⟩
  r.2.t.fns[r.1]?

/-- `sub` under a convention that returns its result through memory. -/
def subPtr : SigConv := { SigConv.ofTypes [.u64, .u64] .u64 with ret := .ptr }

-- under its types' convention `sub` returns one word from its first free slot after its two
-- parameters' slots, and takes the fixed slots and two parameter words
#guard (subFn subTarget.conv).map (fun fn => (fn.ret, fn.words)) == some (retSlots (FR + 2) 1, FR + 2)
-- under a convention that returns through memory the same body returns the result address,
-- and takes the result address as one more argument word
#guard (subFn subPtr).map (fun fn => (fn.ret, fn.words)) == some ([.slot RA], FR + 3)

/-- A function `addr x := (let y := &x; y)` whose body borrows its word parameter, so the body
addresses it. -/
def addrBody : Exp [] [.u64] .u64 := .borrowShr (.var .here) (.atom (.var .here)) (.atom (.var .here))

/-- A statement of the table form stores slot `FR` to offset 0 of the block. -/
def storesFR : Tab.Stmt → Bool
  | .seq a b | .ite _ a b | .while a _ b => storesFR a || storesFR b
  | .store .w64 (.slot b) 0 (.slot r) => b == BP && r == FR
  | _ => false

-- the addressed word parameter arrives in slot `FR` and the entry stores it to its own bytes
#guard !addrBody.wordParam 0
#guard ((addFnSig [] [] ⟨"addr", SigConv.ofTypes [.u64] .u64⟩ addrBody ⟨⟨#[], ∅⟩, ∅⟩).2.t.fns[0]?.map
  (storesFR ·.body)) == some true
-- a parameter the body keeps in its slot is not stored
#guard ((addFnSig [] [] subTarget subBody ⟨⟨#[], ∅⟩, ∅⟩).2.t.fns[0]?.map (storesFR ·.body)) == some false

/-- The table of a module that compiles `sub` from its body and lowers `twice`, which calls `sub`
by signature, with the module's own calls resolved when `resolve`. -/
def ownTable (resolve : Bool) : List Tab.Fn :=
  let st := (addFnSig [] [] subTarget subBody ⟨⟨#[], ∅⟩, ∅⟩).2
  let fns := (addFnSig [] [subTarget] ⟨"twice", SigConv.ofTypes [.u64] .u64⟩ twiceBody st).2.t.fns.toList
  if resolve then resolveOwn fns else fns

/-- The calls in a statement of the table form, each as the index it names. -/
def callees : Tab.Stmt → List Nat
  | .seq a b | .ite _ a b | .while a _ b => callees a ++ callees b
  | .call g _ _ => [g]
  | _ => []

-- resolved, the table names `sub` once and both calls of `twice` go to the compiled `sub`
#guard (ownTable true).map (·.name) == ["sub", "twice"]
#guard ((ownTable true)[1]?.map (callees ·.body)) == some [0, 0]
-- the seeded bug: without resolving, `sub` is named twice, once by its empty callee
#guard (ownTable false).map (·.name) == ["sub", "sub", "twice"]

/-- Each call of `twice` counts the 64 stack bytes that the environment gives `sub`. -/
example (frameModel : FrameModel) : twiceBody.stackBytesSig frameModel (.cons 64 .nil) = 64 := rfl

/-- Without the environment, a call by signature counts nothing. -/
example (frameModel : FrameModel) : twiceBody.stackBytes frameModel = 0 := rfl

end Millipede.Tests.LowerSig
