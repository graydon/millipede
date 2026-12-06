module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of matches

A `match` on an enum loads the tag, tests it against each constructor in turn and binds a copy of
the payload in a new variable. The statement says the `match` simulates when its arms do, and
`Compile/LowerSimSwitch.lean` proves the same of a `match` on numerals.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A `match` on an enum simulates when its arms do. -/
def MatchEnum.Statement : Prop :=
  ∀ width scrut arms, ArmsSim width arms → ExpSim width (.matchEnum scrut arms)

end Millipede.Lower.Sim
