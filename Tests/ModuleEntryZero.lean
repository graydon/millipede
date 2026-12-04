module

public import Tests.Build
public import Tests.Differential.MemFuncs
public import Tests.Differential.SlotFuncs
meta import Tests.Build
meta import Tests.Differential.MemFuncs
meta import Tests.Differential.SlotFuncs

@[expose] public section

/-!
# Tests for the zeros at a function's entry in a module compile

A function that copies a case with a short payload, built in scratch slots, reads some of those
slots before writing them. A module compile writes a zero at a function's entry to each slot that
the function reads before writing and that holds no argument word, so after the register
allocation only argument words are live at its entry, and the function passes the check that pins
each argument of an export to its C argument register. Each call passes zero in those slots, which
the compile checks, and the slots that an export zeroes are recorded in its signature for the
compiles of the modules that import it.

The suite compiles the harness programs of four differential tests with every function in one
module, under the default options and with the Core passes off, when the scratch slots are read in
the tested function itself rather than in the entry function, and each compiles. The seeded bug
drops the zeros of every function but the entry function and reruns the allocation, whose entry
map of the tested function then holds a location that is no C argument register.
-/

namespace Millipede.Tests.ModuleEntryZero

open Millipede Millipede.Tests.Differential

/-- The message of the module compile of the harness program of the two-argument function `e`
named `name`, with every function in one module, under the options `o`, or `ok`. -/
def modular (o : Compile.Options) (name : String) (e : Exp [] (List.replicate 2 Ty.u64) Ty.u64) :
    String :=
  match Tests.splitCompile o (fun _ => "top") "top" [] (harnessProgram (wordHarness name 2 e)) x64Linux with
  | .ok _ => "ok"
  | .error msg => msg

#guard modular {} "mop" mop.exp == "ok"
#guard modular {} "mShape" mShape.exp == "ok"
#guard modular {} "slRet" slRet.exp == "ok"
#guard modular {} "mEnumArr" mEnumArr.exp == "ok"

#guard modular { opt := {} } "mop" mop.exp == "ok"
#guard modular { opt := {} } "mShape" mShape.exp == "ok"
#guard modular { opt := {} } "slRet" slRet.exp == "ok"
#guard modular { opt := {} } "mEnumArr" mEnumArr.exp == "ok"

/-- Whether, with the Core passes off, the allocation of the one module of the harness program of
`e` named `name` pins the arguments of every function to their C argument registers at its entry,
after the zeros of the module's passes when `all`, and otherwise after the zeros of the entry
function alone. -/
def pinnedWith (all : Bool) (name : String) (e : Exp [] (List.replicate 2 Ty.u64) Ty.u64) : Bool :=
  let o : Compile.Options := { opt := {} }
  let T := Mod.x64Tgt o
  match Mod.driverSplit o (fun _ => "top") "top" [] (harnessProgram (wordHarness name 2 e)) x64Linux with
  | .ok [s] =>
    let ws := Mod.argWordsAt s.words 0
    match Mod.passes T o (fun _ => none) 0 ws s.lin with
    | .ok ps =>
      let n := ps.qb.length
      let zs := if all then ps.zs else ps.zs.mapIdx fun j z => if j + 1 = n then z else []
      let a := Mod.attempt T o (fun _ => none) 0 (Mod.withCopies 0 ps.cs zs ps.qb)
        { T.cls with words := some ws }
      (List.range n).all fun j =>
        Mod.entryPins T.k (ws j - Flat.FR) { (default : Mod.Sig) with entry := RegAlloc.mapOf a.2.1 j 0 }
    | .error _ => false
  | _ => false

#guard pinnedWith true "mop" mop.exp
#guard !pinnedWith false "mop" mop.exp
#guard pinnedWith true "mEnumArr" mEnumArr.exp
#guard !pinnedWith false "mEnumArr" mEnumArr.exp

end Millipede.Tests.ModuleEntryZero
