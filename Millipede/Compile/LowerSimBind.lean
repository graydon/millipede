module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of assignments

An assignment lowers its right side into the home of the assigned place, and the statement says
that it simulates when its right side does. A proof shows that `resolvePlace`'s location is the
home of the place's path, which the right side leaves unchanged.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- An assignment simulates when its right side does. -/
def Assign.Statement : Prop :=
  ∀ width p rhs, ExpSim width rhs → ExpSim width (.assign p rhs)

end Millipede.Lower.Sim
