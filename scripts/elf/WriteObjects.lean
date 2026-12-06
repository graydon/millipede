import Millipede.Object
import Millipede.Tests.ObjectSamples

/-!
Write the sample objects as ELF relocatable files into the directory given as the first argument,
and the executables Millipede's linker gives for them. A second argument `seed` writes them
with a seeded bug instead: every relocation forgets that a relative field is measured from its
end, so its addend is 4 too large.
-/

open Millipede Millipede.Obj Millipede.Tests.ObjectSamples

/-- Add 4 to every relocation's addend, which a correct test must notice. -/
def seedBug (obj : Object) : Object :=
  { obj with relocs := obj.relocs.map fun reloc => { reloc with addend := reloc.addend + 4 } }

def writeExecutable (path : String) (objects : List Object) : IO Unit := do
  match Linker.link objects { entry := "_start" } with
  | .error message => throw (IO.userError s!"{path}: {message}")
  | .ok image => IO.FS.writeBinFile path (Elf.writeExecutable image)

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let seeded := args.drop 1 == ["seed"]
  let adjust := if seeded then seedBug else id
  IO.FS.writeBinFile s!"{dir}/exit42.o" (Elf.writeRelocatable exit42)
  IO.FS.writeBinFile s!"{dir}/start.o" (Elf.writeRelocatable (adjust start))
  IO.FS.writeBinFile s!"{dir}/answer.o" (Elf.writeRelocatable (adjust answer))
  writeExecutable s!"{dir}/exit42" [adjust exit42]
  writeExecutable s!"{dir}/answer" [adjust answer, adjust start]
