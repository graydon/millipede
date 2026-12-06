module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of bindings and assignments

A `let` lowers its bound term into the new variable's home and its body into the destination,
and an assignment lowers its right side into the home of the assigned place. Each statement
says the construct simulates when its parts do. A proof of the `let` shows that the home
`homeFor` gives is a `FreshHome`, so `Inv.push` extends `Inv` to the body's scope, and that the
body's value holds no reference to the variable, so `Inv.pop` drops its cell. A proof of the
assignment shows that `resolvePlace`'s location is the home of the place's path, which the right
side leaves unchanged.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A `let` simulates when its bound term and its body do. -/
def LetIn.Statement : Prop :=
  ∀ width ty bound body, ExpSim width bound → ExpSim width body →
    ExpSim width (.letIn ty bound body)

/-- An assignment simulates when its right side does. -/
def Assign.Statement : Prop :=
  ∀ width p rhs, ExpSim width rhs → ExpSim width (.assign p rhs)

end Millipede.Lower.Sim
