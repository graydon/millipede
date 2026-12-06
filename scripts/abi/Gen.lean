import Millipede.Compile.Driver
import Millipede.Target.X64.Toolchain
import Millipede.Object.Emit
import Millipede.Tests.AbiCases

/-!
Compile each case of `Millipede.Tests.AbiCases` with the driver for x86-64 Linux, one module at a
time against the declarations of the C functions it imports. A case `c`
the compiler accepts is written as the ELF relocatable file `DIR/c.o` and its name is listed in
`DIR/compiled`. A case the compiler refuses is listed in `DIR/refused` with the compiler's
message, one case per line, the name and the message separated by a tab.
-/

open Millipede

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: Gen.lean DIR"; pure 2
  IO.FS.createDirAll dir
  let mut compiled := ""
  let mut refused := ""
  for case in Tests.Abi.cases do
    let module := case.module
    match Driver.compileUnit X64.linuxToolchain (Tests.Abi.cDecls module) module with
    | .ok unit =>
      Emit.writeObjectFile (System.FilePath.mk dir / s!"{module.name}.o") unit.object
      compiled := compiled ++ module.name ++ "\n"
    | .error message =>
      refused := refused ++ module.name ++ "\t" ++ message.replace "\n" " " ++ "\n"
  IO.FS.writeFile (System.FilePath.mk dir / "compiled") compiled
  IO.FS.writeFile (System.FilePath.mk dir / "refused") refused
  pure 0
