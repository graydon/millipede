import Millipede.Object
import Millipede.Tests.MachOSamples

/-!
Write the sample arm64 objects as Mach-O relocatable files into the directory given as the first
argument, and the executable Millipede's linker gives for `[exitAnswer, start]`, and print the
relocations each object must hold, one `name offset type symbol` line each. A second argument `seed`
writes them with a seeded bug instead: every `call26` relocation is written as an `abs64`, whose
type number is `ARM64_RELOC_UNSIGNED` instead of `ARM64_RELOC_BRANCH26`.
-/

open Millipede Millipede.Obj Millipede.Tests.MachOSamples

/-- Write every `call26` relocation as an `abs64`, which a correct test must notice. -/
def seedBug (obj : Object) : Object :=
  { obj with relocs := obj.relocs.map fun reloc =>
      if reloc.kind = .call26 then { reloc with kind := .abs64 } else reloc }

/-- The relocations the file of an object named `name` must hold, as `llvm-objdump --macho -r`
names them. -/
def expectedRelocs (name : String) (obj : Object) : String :=
  String.join (obj.relocs.map fun reloc =>
    let kind : String := match reloc.kind with
      | .call26 => "BR26"
      | .abs64 => "UNSIGND"
      | _ => "?"
    s!"{name} {reloc.offset} {kind} {(obj.symbols.getD reloc.symbol default).name}\n")

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  let adjust := if args.drop 1 == ["seed"] then seedBug else id
  for (name, obj) in [("exit_answer", exitAnswer), ("start", start), ("rich", rich)] do
    Emit.writeObjectFile s!"{dir}/{name}.o" (adjust obj) .macho
    IO.print (expectedRelocs name obj)
  match ObjectFormat.macho.link [adjust exitAnswer, adjust start] { entry := "_start" } with
  | .error message => IO.eprintln s!"answer: {message}"; pure 1
  | .ok image =>
    Emit.writeExecutableFile s!"{dir}/answer" ⟨(MachO.executableBytes image).toArray⟩
    pure 0
