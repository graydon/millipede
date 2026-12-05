module

public import Millipede.Top.ModOpt

@[expose] public section

/-!
# Checks of a module's imports against the earlier modules' signatures

The module compiler `Mod.build` refuses an import whose signature, as the module that exports it
recorded it, has another convention than the import's interface or more stack than the interface's
ceiling (`ModSrcI.firstSigOff`), and it optimises a module's library with the Core passes that
`Mod.libOpt` selects.
-/

namespace Millipede

namespace ModSrcI

/-- The first import whose signature in `sigs` is missing, records another convention than the
import's interface, or records more stack than the interface's ceiling, if any. The compile charges
an import the stack its signature records, so this check keeps each export's recorded stack within
the stack that the module's interfaces declare. -/
def firstSigOff (m : ModSrcI) (sigs : String → Option Mod.Sig) : Option String :=
  (m.imports.find? fun x => !((sigs x.decl.name).any fun sg =>
    sg.conv == x.decl.conv && decide (sg.stack ≤ x.decl.stackCeil))).map (·.decl.name)

end ModSrcI

namespace Mod

/-- The optimiser of a module compiled under options `o`: the enabled Core passes at the x64 cost
model. -/
def libOpt (o : Compile.Options) : Opt.LibOpt := o.opt.libOpt Millipede.X64.costModel

end Mod

end Millipede
