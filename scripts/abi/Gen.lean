import Millipede.Compile.Driver
import Millipede.Target.X64.Toolchain
import Millipede.Target.A64.Toolchain
import Millipede.Target.RV64.Toolchain
import Millipede.Object.Emit
import Millipede.Tests.AbiCases

/-!
Compile each case of `Millipede.Tests.AbiCases` with the driver for a target, one module at a
time against the declarations of the C functions it imports. The target is the second argument,
`x86_64-linux` when it is missing, `aarch64-linux` or `riscv64-linux`. On AArch64 a case is left
out when a function of its own or an import it declares returns through a hidden pointer, because
AAPCS64 passes that pointer in `x8` and Millipede's word convention as the first word. A case `c`
the compiler accepts is written as the ELF relocatable file `DIR/c.o` and its name is listed in
`DIR/compiled`. A case the compiler refuses is listed in `DIR/refused` with the compiler's
message, one case per line, the name and the message separated by a tab.
-/

open Millipede

/-- Whether no function of a case and no import it declares returns through a hidden pointer, as a
case must on AArch64. -/
def noWordHidden (module : Core.Module) : Bool :=
  !(module.fns.any (Lower.Convention.hiddenOf .w64 ·.sig) ||
    module.imports.any (Lower.Convention.hiddenOf .w64 ·.2))

/-- Whether a case is one the x86-64 harness has callees for: all but the C functions with a
hidden result pointer that only the harness of the fixed-width targets defines. -/
def x64Case (module : Core.Module) : Bool :=
  module.name != "mp_x_triple" && module.name != "mp_x_hidden7"

/-- The toolchain of a target, and whether a case is compiled for it. -/
def target? : String → Option (Toolchain × (Core.Module → Bool))
  | "x86_64-linux" => some (X64.linuxToolchain, x64Case)
  | "aarch64-linux" => some (A64.linuxToolchain, noWordHidden)
  | "riscv64-linux" => some (RV64.linuxToolchain, fun _ => true)
  | _ => none

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: Gen.lean DIR [TARGET]"; pure 2
  let some (toolchain, wanted) := target?  (args.getD 1 "x86_64-linux")
    | IO.eprintln "unknown target"; pure 2
  IO.FS.createDirAll dir
  let mut compiled := ""
  let mut refused := ""
  for case in Tests.Abi.cases do
    let module := case.module
    if wanted module then
      match Driver.compileUnit toolchain (Tests.Abi.cDecls module) module with
      | .ok unit =>
        Emit.writeObjectFile (System.FilePath.mk dir / s!"{module.name}.o") unit.object
        compiled := compiled ++ module.name ++ "\n"
      | .error message =>
        refused := refused ++ module.name ++ "\t" ++ message.replace "\n" " " ++ "\n"
  IO.FS.writeFile (System.FilePath.mk dir / "compiled") compiled
  IO.FS.writeFile (System.FilePath.mk dir / "refused") refused
  pure 0
