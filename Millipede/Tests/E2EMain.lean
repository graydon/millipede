module

public import Millipede.Tests.E2EPrograms
public import Millipede.Object.Emit
public import Millipede.Target.Target

/-!
# The `millipede-e2e` command

`millipede-e2e DIR [TARGET]` links each program of `Tests.E2E.programs` for the target named,
x86-64 Linux by default, from its units, each compiled on its own for that target by
`Driver.compileUnit`, with `Link.linkUnits`, and writes, for a program `p`, the executable `DIR/p`, its relocatable objects
`DIR/p.0.o`, `DIR/p.1.o` and so on in link order, its ledger `DIR/p.ledger`, `DIR/p.expect`, which holds the exit status
the program must end with, and `DIR/p.out`, which holds the output it must write. A program the build refuses is reported with the build's message,
and the command then exits with status 1. `scripts/test-e2e.sh` runs the command and checks the
files.
-/

open Millipede

/-- Link one program into `dir`, or report why a compile or the link refuses it. -/
def buildInto (toolchain : Toolchain) (dir : System.FilePath) (test : Tests.E2E.TestProgram)
    (expected : Tests.E2E.Expected) : IO Bool := do
  let program := test.entry
  let units := test.unitsFor toolchain
  match units.bind fun units => Link.linkUnits toolchain units program with
  | .error message =>
    IO.eprintln s!"millipede-e2e: {program.name}: {message}"
    pure false
  | .ok built =>
    Emit.writeExecutableFile (dir / program.name) (ByteArray.mk built.executable.toArray)
    for (object, index) in built.objects.zip (List.range built.objects.length) do
      Emit.writeObjectFile (dir / s!"{program.name}.{index}.o") object toolchain.objectFormat
    let ledger : Ledger.Ledger :=
      { program := program.name, executable := program.name, size := built.executable.length,
        syscalls := [], cFunctions := Driver.cFunctions (units.toOption.getD []),
        models := Ledger.loaderModel toolchain.objectFormat.name :: Ledger.leanModels,
        theoremName := none, entryCode := toolchain.entryCode, stackBound := built.stackBound,
        instructionBound := built.stepBound.map toString,
        assumptions := ["the stack lies above the first page and below 2^47"] }
    IO.FS.writeFile (dir / s!"{program.name}.ledger") ledger.render
    IO.FS.writeFile (dir / s!"{program.name}.expect") s!"{expected.status}\n"
    IO.FS.writeFile (dir / s!"{program.name}.out") expected.output
    IO.println s!"millipede-e2e: built {program.name}, stack bound {built.stackBound}"
    pure true

/-- Run `millipede-e2e`. -/
public def main (argv : List String) : IO UInt32 := do
  let usage := "usage: millipede-e2e DIR [TARGET]"
  let (dir, target) ← match argv with
    | [dir] => pure (dir, X64.linuxToolchain.name)
    | [dir, target] => pure (dir, target)
    | _ => IO.eprintln usage; return 2
  let some toolchain := toolchainNamed? target
    | IO.eprintln s!"millipede-e2e: no target {target}; {usage}"; return 2
  IO.FS.createDirAll dir
  let mut ok := true
  for (program, expected) in Tests.E2E.programs do
    ok := (← buildInto toolchain dir program expected) && ok
  pure (if ok then 0 else 1)
