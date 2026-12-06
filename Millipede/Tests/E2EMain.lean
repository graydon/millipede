module

public import Millipede.Tests.E2EPrograms
public import Millipede.Object.Emit

/-!
# The `millipede-e2e` command

`millipede-e2e DIR` links each program of `Tests.E2E.programs` for x86-64 Linux from its units,
each compiled on its own by `Driver.compileUnit`, with `Link.linkUnits`, and writes, for a program `p`, the executable `DIR/p`, its relocatable objects
`DIR/p.0.o`, `DIR/p.1.o` and so on in link order, its ledger `DIR/p.ledger`, `DIR/p.expect`, which holds the exit status
the program must end with, and `DIR/p.out`, which holds the output it must write. A program the build refuses is reported with the build's message,
and the command then exits with status 1. `scripts/test-e2e.sh` runs the command and checks the
files.
-/

open Millipede

/-- Link one program into `dir`, or report why a compile or the link refuses it. -/
def buildInto (dir : System.FilePath) (test : Tests.E2E.TestProgram)
    (expected : Tests.E2E.Expected) : IO Bool := do
  let program := test.entry
  match test.units.bind fun units => Link.linkUnits X64.linuxToolchain units program with
  | .error message =>
    IO.eprintln s!"millipede-e2e: {program.name}: {message}"
    pure false
  | .ok built =>
    Emit.writeExecutableFile (dir / program.name) (ByteArray.mk built.executable.toArray)
    for (object, index) in built.objects.zip (List.range built.objects.length) do
      Emit.writeObjectFile (dir / s!"{program.name}.{index}.o") object
    let ledger : Ledger.Ledger :=
      { program := program.name, executable := program.name, size := built.executable.length,
        syscalls := [], cFunctions := [], models := Ledger.loaderModel :: Ledger.leanModels,
        theoremName := none, entryCode := X64.linuxToolchain.entryCode, stackBound := built.stackBound,
        instructionBound := built.stepBound.map toString,
        assumptions := ["the stack lies above the first page and below 2^47"] }
    IO.FS.writeFile (dir / s!"{program.name}.ledger") ledger.render
    IO.FS.writeFile (dir / s!"{program.name}.expect") s!"{expected.status}\n"
    IO.FS.writeFile (dir / s!"{program.name}.out") expected.output
    IO.println s!"millipede-e2e: built {program.name}, stack bound {built.stackBound}"
    pure true

/-- Run `millipede-e2e`. -/
public def main (argv : List String) : IO UInt32 := do
  match argv with
  | [dir] =>
    IO.FS.createDirAll dir
    let mut ok := true
    for (program, expected) in Tests.E2E.programs do
      ok := (← buildInto dir program expected) && ok
    pure (if ok then 0 else 1)
  | _ => IO.eprintln "usage: millipede-e2e DIR"; pure 2
