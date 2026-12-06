module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of matches

A `match` on an enum loads the tag, tests it against each constructor in turn and binds a copy of
the payload in a new variable, and a `match` on numerals tests the scrutinee against each case in
turn. Each statement says the `match` simulates when its arms do.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A `match` on an enum simulates when its arms do. -/
def MatchEnum.Statement : Prop :=
  ∀ width scrut arms, ArmsSim width arms → ExpSim width (.matchEnum scrut arms)

/-- A `match` on numerals simulates when its arms and its default do. -/
def Switch.Statement : Prop :=
  ∀ width scrut cases arms dflt, ArmsSim width arms → ExpSim width dflt →
    ExpSim width (.switch scrut cases arms dflt)

end Millipede.Lower.Sim
