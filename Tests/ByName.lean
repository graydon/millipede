module

public import Millipede.Meta.MpDef
meta import Millipede.Meta.MpDef

@[expose] public section

/-!
# Tests of the terms that call by name

`mp def f` emits `f.lexp`, which calls each callee by name, and `f.closure`, which gives each
callee's site name and term, and proves that `f.lexp` closed under `f.closure` is `f.exp`. The
function `twice` below calls `sub1` twice and `bumpBy` once, so its closure holds the two callees,
sorted by site name. A library of the three by-name terms has, by `FLib.closure_cons_of` and each
function's `close_eq`, the closure whose bodies are the three `exp` terms.

The seeded bug `closure-name` gives every callee of the closure the name `_`, so the closed term
differs from `f.exp` at each call site, and the kernel rejects `f.close_eq`.

`mp program prog` places the by-name terms of the functions that its `init` and `step` reach in a
library, each after its callees, and the table of its closure lists them newest first. The library
program `prog.libProg` closes to `prog`.
-/

namespace Millipede.Tests.ByName

open Millipede

mp def sub1 (x : UInt64) : UInt64 := x -% 1

mp def bumpBy (a : &mut UInt64) (d : UInt64) : Unit := do
  a := a +% d
  ()

mp def twice (x : UInt64) : UInt64 := do
  let mut y := sub1 (sub1 x)
  let _ := bumpBy (&mut y) 5
  y

example : (twice 10).run = 13 := rfl

example : twice.closure.name .here = "Millipede.Tests.ByName.bumpBy" := rfl
example : twice.closure.name (.there .here) = "Millipede.Tests.ByName.sub1" := rfl

/-- The signatures of `sub1`, of `bumpBy`, a reference function, and of `twice`. -/
abbrev sigSub : FSig := ⟨[.u64], .u64, fun _ => True⟩
abbrev sigBump : FSig := ⟨[.u64, .u64], .pair .unit (.tup [.u64]), fun env => env.wf ∧ bumpBy.req env⟩
abbrev sigTwice : FSig := ⟨[.u64], .u64, fun _ => True⟩

/-- The library of the three functions, each placed after its callees. -/
noncomputable def lib : FLib [] [sigTwice, sigBump, sigSub] :=
  ((FLib.nil.cons "Millipede.Tests.ByName.sub1" sigSub .nil sub1.lexp).cons
    "Millipede.Tests.ByName.bumpBy" sigBump .nil bumpBy.lexp).cons "Millipede.Tests.ByName.twice"
    sigTwice (.cons .here (.cons (.there .here) .nil)) twice.lexp

/-- The closure of the library holds each function's `exp` term. -/
theorem lib_closure : lib.closure = .cons "Millipede.Tests.ByName.twice" twice.exp
    (.cons "Millipede.Tests.ByName.bumpBy" bumpBy.exp
      (.cons "Millipede.Tests.ByName.sub1" sub1.exp .nil)) :=
  have h1 := FLib.closure_cons_of (Kc := .nil) (Kf := sub1.closure) (L := .nil) rfl
    "Millipede.Tests.ByName.sub1" sigSub .nil rfl sub1.close_eq
  have h2 := FLib.closure_cons_of (Kf := bumpBy.closure) h1 "Millipede.Tests.ByName.bumpBy"
    sigBump .nil rfl bumpBy.close_eq
  FLib.closure_cons_of (Kf := twice.closure) h2 "Millipede.Tests.ByName.twice" sigTwice
    (.cons .here (.cons (.there .here) .nil)) rfl twice.close_eq

/-! ## The library of a program -/

mp def pInit : UInt64 := sub1 7

mp def pStep (s : &mut UInt64) : Unit := do
  s := twice s
  let _ := bumpBy (&mut s) 1
  ()

mp program prog (root : UInt64) init pInit step pStep

-- the library holds `pStep` after its callees `twice`, `bumpBy` and `sub1`, and `pInit` is `init`
example : prog.compLib.T.map (·.name) = ["Millipede.Tests.ByName.pStep",
    "Millipede.Tests.ByName.twice", "Millipede.Tests.ByName.bumpBy",
    "Millipede.Tests.ByName.sub1"] := by decide
example : prog.libProg.closed = prog := prog.closed_eq
example : Compile.Lib prog := prog.compLib

/-- A `step` with one callee, under an `init` that calls nothing. -/
mp def rInit (s : &mut UInt64) : Unit := do
  s := sub1 s
  ()

mp def rStart : UInt64 := 3

mp program progR (root : UInt64) init rStart step rInit

example : progR.compLib.T.length = 2 := by decide
example : progR.libProg.closed = progR := progR.closed_eq

/-- An `init` with a precondition is a reference function, which the library holds and the
program's `init` calls by name. -/
mp def qInit requires True : UInt64 := sub1 4

mp program progQ (root : UInt64) init qInit step rInit

example : progQ.compLib.T.map (·.name) = ["Millipede.Tests.ByName.rInit",
    "Millipede.Tests.ByName.qInit", "Millipede.Tests.ByName.sub1"] := by decide
example : progQ.libProg.closed = progQ := progQ.closed_eq

/--
error: the kernel rejected the generated theorem `Millipede.Tests.ByName.twiceM.close_eq`; its error follows
---
error: (kernel) declaration type mismatch, 'Millipede.Tests.ByName.twiceM.close_eq' has type
  twiceM.exp = twiceM.exp
but it is expected to have type
  Exp.close twiceM.closure twiceM.lexp = twiceM.exp
-/
#guard_msgs in
set_option mp.selftest.doMutant "closure-name" in
mp def twiceM (x : UInt64) : UInt64 := sub1 (sub1 x)

end Millipede.Tests.ByName
