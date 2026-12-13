import Millipede.Compile.Driver
import Millipede.Target.X64.Toolchain
import Millipede.Target.A64.Toolchain
import Millipede.Target.RV64.Toolchain
import Millipede.Object.Emit
import Millipede.Tests.AbiCases

/-!
Compile each case of `Millipede.Tests.AbiCases` with the driver for a target, one module at a
time against the declarations of the C functions it imports. The target is the second argument,
`x86_64-linux` when it is missing, `aarch64-linux` or `riscv64-linux`. On the last two only the
cases in which a Millipede function calls C are compiled, except the two whose C callee returns a
result through a hidden pointer, because AAPCS64 and the RISC-V psABI neither take it as Millipede
passes it nor return it. A case `c`
the compiler accepts is written as the ELF relocatable file `DIR/c.o` and its name is listed in
`DIR/compiled`. A case the compiler refuses is listed in `DIR/refused` with the compiler's
message, one case per line, the name and the message separated by a tab.
-/

open Millipede

/-- Whether a case is one in which a Millipede function calls C, and its C callee returns no
hidden result pointer. -/
def callsC (name : String) : Bool :=
  (name.startsWith "mp_x_" || name.startsWith "mp_y_" || name.startsWith "mp_z") &&
    name != "mp_y_triple" && name != "mp_y_hidden8"

/-- Whether a case is one the x86-64 harness has callees for: all but the C functions with a
hidden result pointer that only the harness of the fixed-width targets defines. -/
def x64Case (name : String) : Bool :=
  name != "mp_x_triple" && name != "mp_x_hidden7"

/-- The toolchain of a target, and whether a case is compiled for it. -/
def target? : String → Option (Toolchain × (String → Bool))
  | "x86_64-linux" => some (X64.linuxToolchain, x64Case)
  | "aarch64-linux" => some (A64.linuxToolchain, callsC)
  | "riscv64-linux" => some (RV64.linuxToolchain, callsC)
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
    if wanted module.name then
      match Driver.compileUnit toolchain (Tests.Abi.cDecls module) module with
      | .ok unit =>
        Emit.writeObjectFile (System.FilePath.mk dir / s!"{module.name}.o") unit.object
        compiled := compiled ++ module.name ++ "\n"
      | .error message =>
        refused := refused ++ module.name ++ "\t" ++ message.replace "\n" " " ++ "\n"
  IO.FS.writeFile (System.FilePath.mk dir / "compiled") compiled
  IO.FS.writeFile (System.FilePath.mk dir / "refused") refused
  pure 0
