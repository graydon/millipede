module

public import Millipede.Object.ModuleFile
public import Millipede.Top.ModFrontL

@[expose] public section

/-!
# A whole program as one module

`Mod.buildOne o p t` compiles program `p` as a single module that imports nothing and holds every
function and the entry function, and links it alone with `Mod.link`, which returns the file's
bytes, built by `Mod.build`.
`Mod.buildSrc o m` builds the module `m` for x64 Linux in the same way, which for a program over a
library is the library's source, each function of the library a member compiled once.
-/

namespace Millipede

namespace Mod

/-- The bytes of the executable file of program `p` compiled as one module for target `t` under
options `o`. The program must pass the checks before lowering (`Compile.checks`: the borrow
checker and the certificates of the building blocks), and the module is built by `Mod.build` from
the source `ModSrcI.ofProgram`, which imports and exports nothing and holds `p` as its root
program, and linked alone. Only x64 Linux is supported. -/
def buildOne (o : Compile.Options) (p : Program) (t : Target) : Except String ByteArray := do
  unless t.name == x64Linux.name do throw ("compile: unsupported target " ++ t.name)
  if !Compile.checks p then throw Compile.checksMsg
  unless (p.init.calls ++ p.step.calls).isEmpty do
    throw "compile: a program that calls functions is built from its library (`mp_lib_src%`)"
  let bs ← link (x64Tgt o) (← build o (ModSrcI.ofProgram "main" p) (fun _ => none))
  pure ⟨bs.toArray⟩

/-- The bytes of the executable file for x64 Linux of the module `m`, which imports nothing and holds
a root program, built by `Mod.build` under options `o` and linked alone. -/
def buildSrc (o : Compile.Options) (m : ModSrcI) : Except String ByteArray := do
  let bs ← link (x64Tgt o) (← build o m (fun _ => none))
  pure ⟨bs.toArray⟩

/-- Writes the executable file of the module `m` for x64 Linux under options `o` to `out`, built by
`Mod.buildSrc`, and marks it executable. It throws the refusal when `m` does not build. -/
def writeOne (m : ModSrcI) (out : String) (o : Compile.Options := {}) : IO Unit := do
  match buildSrc o m with
  | .error e => throw (IO.userError e)
  | .ok b =>
    IO.FS.writeBinFile out b
    IO.setAccessRights out
      { user := { read := true, write := true, execution := true },
        group := { read := true, execution := true },
        other := { read := true, execution := true } }

end Mod

end Millipede
