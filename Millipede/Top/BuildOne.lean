module

public import Millipede.Top.Modules
public import Millipede.Top.ModFrontL

@[expose] public section

/-!
# A whole program as one module

`Mod.buildOne o p t` compiles program `p` as a single module that imports nothing and holds every
function and the entry function, and links it alone with `Mod.link`, which returns the file's
bytes, built by `Mod.build`.
`Mod.buildLib o l t` builds a program over a library `l` in the same way, with each function of the
library compiled once.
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
  let bs ← link (x64Tgt o) (← build o (ModSrcI.ofProgram "main" p) (fun _ => none))
  pure ⟨bs.toArray⟩

/-- The bytes of the executable file of the program `p` over the library `l`, compiled as one
module for target `t` under options `o`, as `buildOne` does, with the checks before lowering run
over the library's table so that each function is checked once. -/
def buildLib (o : Compile.Options) {p : Program} (l : Compile.Lib p) (t : Target) :
    Except String ByteArray := do
  unless t.name == x64Linux.name do throw ("compile: unsupported target " ++ t.name)
  if !Compile.checksT l.T l.lp.closed then throw Compile.checksMsg
  let bs ← link (x64Tgt o) (← build o (ModSrcI.ofProgram "main" l.lp.closed) (fun _ => none))
  pure ⟨bs.toArray⟩

/-- Writes the executable file of `p` for x64 Linux under options `o` to `out`, built by
`Mod.buildOne`, and marks it executable. It throws the refusal when `p` does not build. -/
def writeOne (p : Program) (out : String) (o : Compile.Options := {}) : IO Unit := do
  match buildOne o p x64Linux with
  | .error e => throw (IO.userError e)
  | .ok b =>
    IO.FS.writeBinFile out b
    IO.setAccessRights out
      { user := { read := true, write := true, execution := true },
        group := { read := true, execution := true },
        other := { read := true, execution := true } }

end Mod

end Millipede
