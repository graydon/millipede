module

public import Millipede.Link.LinkShape

@[expose] public section

/-!
# The compiled shape of a body-free module build

A module build that knows its imports only by their interfaces must give the same compiled shape as
`Mod.build` does today, a `Part` whose output is the build's output and which meets
`Part.Compiled` of the x64 link, so that the link proofs over `Part` apply to it. `BuildI.Compiled.Statement` is
that claim for a given build function, open until the body-free build exists and is proved.
-/

namespace Millipede

/-- Every output of the module build `build` is the output of a compiled `Part`. The build's source
type is a parameter, so the statement applies to a build over any form of module source. -/
def BuildI.Compiled.Statement {Src : Type 1} (build : Src → Except String Mod.Out) : Prop :=
  ∀ (m : Src) (out : Mod.Out), build m = .ok out → ∃ P : Comp.X64.Part, P.out = out ∧ P.Compiled

end Millipede
