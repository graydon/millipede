module

public import Millipede.Top.Modules
public import Millipede.Top.ModFrontL
public import Millipede.Top.ModTab

@[expose] public section

/-!
# A whole program as one module

`Mod.buildOne o p t` compiles program `p` as a single module that imports nothing and holds every
function and the entry function, and links it alone with `Mod.link`, which returns the file's
bytes. For x64 Linux the module is compiled by `Mod.build`; other targets run the Core passes of `o`
on the program, lower it, split it into the one module and compile that module with `Mod.compile`.
`Mod.buildLib o l t` builds a program over a library `l` in the same way, with each function of the
library compiled once.
-/

namespace Millipede

namespace Mod

/-- The module of the lowered program `l` as one module named `main`, compiled for target `t`
under options `o` and linked alone, with the compiled module. `defs` defines the functions, which
the split reads for the result types of exports, and none is needed when no function is exported. -/
def buildLowered (o : Compile.Options) (t : Target) (l : Compile.Lowered) (defs : FnTable := []) :
    Except String (List UInt8 × List Out) := do
  let some T := Tgt.of? t o | throw ("compile: unsupported target " ++ t.name)
  let srcs ← splitUnits (fun _ => "main") "main" "program" ⟨"", "", [], []⟩ l defs
  let outs ← compileAll T (options o) srcs
  let bs ← link T outs
  pure (bs, outs)

/-- The bytes of the executable file of program `p` compiled as one module for target `t` under
options `o`. For x64 Linux the program must pass the checks before lowering (`Compile.checks`: the
borrow checker and the certificates of the building blocks), and the module is built by `Mod.build`
from the source `ModSrcI.ofProgram`, which imports and exports nothing and holds `p` as its root
program, and linked alone. Other
targets, which `Mod.build` does not compile, run the Core passes of `o`, lower the program over the
table `tab` of its named functions when there is one, and compile its single unit. -/
def buildOne (o : Compile.Options) (p : Program) (t : Target) (tab : Option (ProgTab p) := none) :
    Except String ByteArray := do
  if t.name == x64Linux.name then
    if !Compile.checks p then throw Compile.checksMsg
    let out ← build o (ModSrcI.ofProgram "main" p) (fun _ => none)
    let bs ← link (x64Tgt o) [out]
    pure ⟨bs.toArray⟩
  else
    let some T := Tgt.of? t o | throw ("compile: unsupported target " ++ t.name)
    let ol := optimizedL o T.target p [] tab
    let l ← ol.lowered
    let (bs, _) ← buildLowered o t l (coreDefs ol.prog)
    pure ⟨bs.toArray⟩

/-- The bytes of the executable file of the program `p` over the library `l`, compiled as one
module for target `t` under options `o`. For x64 Linux the module is built by `Mod.build` from the
source `ModSrcI.ofProgram` of the library's closed program, after the checks before lowering run
over the library's table, so that each function is checked once. Other targets compile the library's closed program, which is `p`, over the
library's table (`Compile.Lib.progTab`). -/
def buildLib (o : Compile.Options) {p : Program} (l : Compile.Lib p) (t : Target) :
    Except String ByteArray := do
  if t.name == x64Linux.name then
    if !Compile.checksT l.T l.lp.closed then throw Compile.checksMsg
    let out ← build o (ModSrcI.ofProgram "main" l.lp.closed) (fun _ => none)
    let bs ← link (x64Tgt o) [out]
    pure ⟨bs.toArray⟩
  else
    buildOne o l.lp.closed t (some l.progTab)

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
