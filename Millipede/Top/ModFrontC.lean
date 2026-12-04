module

public import Millipede.Top.ModFront
public import Millipede.Object.ModuleC

@[expose] public section

/-!
# The compiler of one module that calls C functions

`Mod.buildC` compiles a module whose source declares the C functions it calls (`ModSrc.cImports`)
for the system linker: it runs the front of `Mod.build` on the module and compiles the unit with
`Mod.compileC`, which accepts each C call that agrees with the module's declarations. A module
without C functions compiles as under `Mod.build`, on the target that also accepts C calls.
-/

namespace Millipede.Mod

/-- The compiler of one module for the system linker on x64 Linux: from options `o`, the module's
source `m` and the signatures `sigs` of the functions that earlier modules export, it compiles the
unit of `Mod.front` with `Mod.compileC` against the module's C functions, or refuses. -/
def buildC (o : Compile.Options) (m : ModSrc) (sigs : String → Option Sig) : Except String Out := do
  let s ← front o { m with cImports := [] }
  compileC o m.cImports s sigs

end Millipede.Mod
