module

public import Millipede.Tests.E2EPrograms
public import Millipede.Object.Emit

/-!
# The `millipede-e2e` command

`millipede-e2e DIR` builds each program of `Tests.E2E.programs` for x86-64 Linux with
`Link.build` and writes, for a program `p`, the executable `DIR/p`, its relocatable objects
`DIR/p.0.o`, `DIR/p.1.o` and so on in link order, and `DIR/p.expect`, which holds the exit status
the program must end with. A program the build refuses is reported with the build's message,
and the command then exits with status 1. `scripts/test-e2e.sh` runs the command and checks the
files.
-/

open Millipede

/-- Build one program into `dir`, or report why the build refuses it. -/
def buildInto (dir : System.FilePath) (program : Link.Program) (status : Nat) : IO Bool := do
  match Link.build X64.linuxToolchain program with
  | .error message =>
    IO.eprintln s!"millipede-e2e: {program.name}: {message}"
    pure false
  | .ok built =>
    Emit.writeExecutableFile (dir / program.name) (ByteArray.mk built.executable.toArray)
    for (object, index) in built.objects.zip (List.range built.objects.length) do
      Emit.writeObjectFile (dir / s!"{program.name}.{index}.o") object
    IO.FS.writeFile (dir / s!"{program.name}.expect") s!"{status}\n"
    IO.println s!"millipede-e2e: built {program.name}, stack bound {built.stackBound}"
    pure true

/-- Run `millipede-e2e`. -/
public def main (argv : List String) : IO UInt32 := do
  match argv with
  | [dir] =>
    IO.FS.createDirAll dir
    let mut ok := true
    for (program, status) in Tests.E2E.programs do
      ok := (← buildInto dir program status) && ok
    pure (if ok then 0 else 1)
  | _ => IO.eprintln "usage: millipede-e2e DIR"; pure 2
