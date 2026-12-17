import Millipede.Object.Dwarf
import Millipede.Tests.ObjectSamples
import Millipede.Tests.Dwarf

/-!
Emit sample DWARF-annotated ELF64 executables and relocatable objects into an output directory so
`scripts/test-dwarf.sh` can verify them with `readelf`, `objdump`, `llvm-dwarfdump`, GNU `ld`/`gcc`,
and direct execution. Pass `<dir> seed` to emit intentionally corrupted DWARF files for negative
checks.
-/

open Millipede
open Millipede.Tests.ObjectSamples
open Millipede.Tests.Dwarf

def writeBytes (path : String) (bytes : List UInt8) : IO Unit :=
  IO.FS.writeBinFile path ⟨bytes.toArray⟩

def objDebug (source symName : String) (obj : Obj.Object) (withTypes : Bool) : Dwarf.DebugUnit :=
  let len := (obj.sections.getD 0 default).bytes.length
  { producer := "Millipede 0.1",
    sourceFile := source,
    compDir := "/workspace",
    lowPc := 0,
    highPc := len,
    types := if withTypes then sampleTypeBuild.builder.types else [],
    subprograms :=
      [{ name := symName, lowPc := 0, highPc := len,
         declFile := 1, declLine := 1,
         returnType? := if withTypes then some sampleTypeBuild.index else none }],
    lineProgram :=
      { files := [{ name := source }],
        rows := Dwarf.lineRowsOfOffsets 0 [0] 1 1,
        endPc := len } }

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let seeded := args.drop 1 == ["seed"]
  let execBytes := Dwarf.executableBytes linkedExecImage (linkedExecDebug linkedExecImage)
  if seeded then
    writeBytes s!"{dir}/seed-alloc" (seedAllocFlagOnDebugLine execBytes)
    writeBytes s!"{dir}/seed-bad-ver" (seedBadDebugLineVersion execBytes)
  else
    let exit42Base := (exit42ExecImage.segments.getD 0 default).vaddr
    writeBytes s!"{dir}/exec-linked" execBytes
    writeBytes s!"{dir}/exec-pie"
      (Dwarf.executableBytes linkedDynImage (linkedExecDebug linkedDynImage))
    writeBytes s!"{dir}/exec-exit42"
      (Dwarf.executableBytes exit42ExecImage (makeExit42Debug exit42Base))
    writeBytes s!"{dir}/exit42.o"
      (Dwarf.relocatableBytes exit42 (makeExit42Debug 0))
    writeBytes s!"{dir}/answer.o"
      (Dwarf.relocatableBytes answer (objDebug "answer.mp" "exit_answer" answer true))
    writeBytes s!"{dir}/start-plain.o"
      (Elf.relocatableBytes start)
    writeBytes s!"{dir}/start-dwarf.o"
      (Dwarf.relocatableBytes start (objDebug "start.mp" "_start" start false))
    writeBytes s!"{dir}/a64.o"
      (Dwarf.relocatableBytes aarch64Sample (tinyObjDebug "a64.mp"))
    writeBytes s!"{dir}/rv64.o"
      (Dwarf.relocatableBytes riscv64Sample (tinyObjDebug "rv64.mp"))
    writeBytes s!"{dir}/multi.o"
      (Dwarf.relocatableBytes multiFnObj (multiFnDebug 0))
