import Millipede.Object
import Millipede.Tests.ObjectSamples

/-! Write the sample objects as ELF relocatable files into the directory given as argument. -/

open Millipede

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.writeBinFile s!"{dir}/exit42.o" (Elf.writeRelocatable Tests.ObjectSamples.exit42)
  IO.FS.writeBinFile s!"{dir}/start.o" (Elf.writeRelocatable Tests.ObjectSamples.start)
  IO.FS.writeBinFile s!"{dir}/answer.o" (Elf.writeRelocatable Tests.ObjectSamples.answer)
