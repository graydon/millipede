import Millipede.Object
import Millipede.Target.X64.Windows
import Millipede.Tests.PeSamples

/-!
Write the sample x86-64 objects and the runtime's object as COFF relocatable files into the
directory given as the first argument, and the executable Millipede's linker gives for `answer`
with the runtime, and print the relocations each object must hold, one `name offset type symbol`
line each. A second argument `seed` writes them with a seeded bug instead: every `pc32`
relocation is written as an `abs64`, whose type is `IMAGE_REL_AMD64_ADDR64` instead of `REL32`.
-/

open Millipede Millipede.Obj Millipede.Tests.PeSamples

/-- Write every `pc32` relocation as an `abs64`, which a correct test must notice. -/
def seedBug (obj : Object) : Object :=
  { obj with relocs := obj.relocs.map fun reloc =>
      if reloc.kind = .pc32 then { reloc with kind := .abs64 } else reloc }

/-- The relocations the file of an object named `name` must hold, as `llvm-objdump -r` names
them. -/
def expectedRelocs (name : String) (obj : Object) : String :=
  String.join (obj.relocs.map fun reloc =>
    let kind : String := match reloc.kind with
      | .pc32 => if Coff.rel32Type reloc.addend = 4 then "IMAGE_REL_AMD64_REL32"
        else s!"IMAGE_REL_AMD64_REL32_{Coff.rel32Type reloc.addend - 4}"
      | .abs64 => "IMAGE_REL_AMD64_ADDR64"
      | _ => "?"
    s!"{name} {reloc.offset} {kind} {(obj.symbols.getD reloc.symbol default).name}\n")

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  let adjust := if args.drop 1 == ["seed"] then seedBug else id
  let format : ObjectFormat := .pe X64.runtimePrelude
  let runtime : List (String × Object) := X64.runtimePrelude.map fun obj => ("runtime", obj)
  for (name, obj) in [("answer", answer), ("rich", rich)] ++ runtime do
    Emit.writeObjectFile s!"{dir}/{name}.o" (adjust obj) format
    IO.print (expectedRelocs name obj)
  match (ObjectFormat.pe (X64.runtimePrelude.map adjust)).link [adjust answer] { entry := "_start" } with
  | .error message => IO.eprintln s!"answer: {message}"; pure 1
  | .ok image =>
    Emit.writeExecutableFile s!"{dir}/answer.exe" ⟨(Pe.executableBytes image).toArray⟩
    pure 0
