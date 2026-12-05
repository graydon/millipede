module

public import Millipede.Top.ModOpt

@[expose] public section

/-!
# The imports of a module, as its own interfaces give them

The module compiler `Mod.build` knows each import only by the import's interface: its name, its
convention and its declared stack (`ModSrcI.importDecls`), from which the backend computes the
import's signature. It optimises a module's library with the Core passes that `Mod.libOpt` selects.
-/

namespace Millipede

namespace ModSrcI

/-- Each import's name, convention and declared stack ceiling, from its interface, in order. This is
all the compile of module `m` reads of the functions it imports. -/
def importDecls (m : ModSrcI) : List (String × SigConv × Nat) :=
  m.imports.map fun x => (x.decl.name, x.decl.conv, x.decl.stackCeil)

end ModSrcI

namespace Mod

/-- The optimiser of a module compiled under options `o`: the enabled Core passes at the x64 cost
model. -/
def libOpt (o : Compile.Options) : Opt.LibOpt := o.opt.libOpt Millipede.X64.costModel

end Mod

end Millipede
