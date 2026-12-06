import Millipede.Target.X64.Emit
import Millipede.Object.Elf
import Millipede.Tests.SelectSamples

/-!
Write the sample Lin module of `Millipede.Tests.SelectSamples` as an ELF relocatable file, at
the path given as the first argument. A second argument `seed` writes it with a seeded bug
instead: every `sub` the selector emits becomes an `add`, and the move that breaks a cycle of
argument moves is dropped.
-/

open Millipede Millipede.X64

/-- The seeded bug: `sub` becomes `add` and the first move into `r10` after a `call` is lost. -/
def seedBug (instrs : List Instr) : List Instr :=
  instrs.filterMap fun
    | .aluRR .sub dst src => some (.aluRR .add dst src)
    | .aluRI .sub dst imm => if dst == .rsp then some (.aluRI .sub dst imm) else some (.aluRI .add dst imm)
    | .movRR .r10 src => if src == .rcx then some (.movRR .r10 src) else none
    | instr => some instr

def main (args : List String) : IO Unit := do
  let path := args.headD "select.o"
  let seeded := args.drop 1 == ["seed"]
  let selectFn := if seeded then fun fn => seedBug <$> select fn else select
  match emitModuleWith selectFn Tests.SelectSamples.sampleModule with
  | .error message => throw (IO.userError message)
  | .ok obj => IO.FS.writeBinFile path (Elf.writeRelocatable obj)
