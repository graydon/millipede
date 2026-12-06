module

public import Millipede.Object.LoaderX64
public import Millipede.Object.Link
public import Millipede.Tests.ObjectSamples
meta import Millipede.Object.LoaderX64
meta import Millipede.Object.Link
meta import Millipede.Tests.ObjectSamples

/-!
# Running linked programs on the machine model

A linked sample program is written as an executable, loaded by the loader model and run on the
x86-64 machine model, and it must exit with status 42, as the same executable does on the host
in `scripts/test-elf.sh`. Seeding an addend off by one in `Linker.relocField` makes the call land
inside `mov edi, 42`, and the run no longer exits with 42.
-/

namespace Millipede.Tests.ObjectRun

open Millipede Millipede.Obj Millipede.Tests.ObjectSamples

/-- The start configuration: a bias of 0x10000000 and a stack of 64 KiB below 0x7fff0000 over a
background of `0xcc` bytes. -/
def config : Loader.LoadConfig :=
  { loadBias := 0x10000000, stackTop := 0x7fff0000, stackSize := 0x10000,
    background := fun _ => 0xcc }

/-- The exit status of a program linked from `objects`, run for at most `fuel` steps from the
start configuration of the tests, or `none` when it does not exit. -/
def exitStatus (objects : List Object) (fuel : Nat) : Option Nat := do
  let image ← (Linker.link objects { entry := "_start" }).toOption
  let loaded ← (Loader.load .x86_64 config (Elf.executableBytes image)).toOption
  let env : X64.MachEnv :=
    Loader.machEnv loaded [] .linux fun _ _ => { result := 0, bytesOut := [] }
  match X64.run env fuel (Loader.initialState loaded) with
  | .exited state => state.exitStatus
  | _ => none

#guard exitStatus [exit42] 10 = some 42
#guard exitStatus [exitCall, start] 10 = some 42

end Millipede.Tests.ObjectRun
