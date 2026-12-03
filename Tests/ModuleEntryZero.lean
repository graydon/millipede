module

public import Tests.Differential.MemFuncs
public import Tests.Differential.SlotFuncs
meta import Tests.Differential.MemFuncs
meta import Tests.Differential.SlotFuncs

@[expose] public section

/-!
# Tests for the zeros at the entry function's entry in a module compile

The entry function of a program starts in a frame of zeros, and a program whose Core passes inline
a function with a case built in scratch slots reads some of those slots in the entry function
before writing them. A module compile writes a zero to each such slot at the entry function's
entry, so after the register allocation no location is live there and the entry function passes
the check that pins each argument of an export to its C argument register. The suite compiles the
harness programs of four differential tests with every function in one module under the default
options, and each compiles. With the Core passes off the scratch slots are read in the tested
function itself, which other modules may call, so a module compile refuses it.
-/

namespace Millipede.Tests.ModuleEntryZero

open Millipede Millipede.Tests.Differential

/-- The message of the module compile of the harness program of the two-argument function `e`
named `name`, with every function in one module, under the options `o`, or `ok`. -/
def modular (o : Compile.Options) (name : String) (e : Exp [] (List.replicate 2 Ty.u64) Ty.u64) :
    String :=
  match compileModular o (fun _ => "top") "top" [] (harnessProgram (wordHarness name 2 e)) x64Linux with
  | .ok _ => "ok"
  | .error msg => msg

#guard modular {} "mop" mop.exp == "ok"
#guard modular {} "mShape" mShape.exp == "ok"
#guard modular {} "slRet" slRet.exp == "ok"
#guard modular {} "mEnumArr" mEnumArr.exp == "ok"

#guard modular { opt := {} } "mop" mop.exp ==
  "module top: the register allocation does not keep each argument of [mop] in its C argument register at entry"

end Millipede.Tests.ModuleEntryZero
