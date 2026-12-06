module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of control

Loops. The statement says that a loop simulates when its body does, and
`Compile/LowerSimControlProofs.lean` proves the same of sequences, conditionals, `break` and
`continue`. A loop becomes a Flat `block` around a `loop` around a second `block`, so `break` is
`br 2` and `continue` is `br 0` from the body's own level, which is how `Finish` relates the
signals.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A loop simulates when its body does. -/
def Loop.Statement : Prop :=
  ∀ width ty lo hi limit body, ExpSim width body → ExpSim width (.loop ty lo hi limit body)

end Millipede.Lower.Sim
