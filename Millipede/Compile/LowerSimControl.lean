module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of control

Sequences, conditionals, loops, `break`, `continue` and `return`. Each statement says the
construct simulates when its parts do. A loop becomes a Flat `block`
around a `loop` around a second `block`, so `break` is `br 2` and `continue` is `br 0` from the
body's own level, which is how `Finish` relates the signals.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A sequence simulates when its two terms do. -/
def Seq.Statement : Prop :=
  ∀ width first second, ExpSim width first → ExpSim width second →
    ExpSim width (.seq first second)

/-- A conditional simulates when its branches do. -/
def Ite.Statement : Prop :=
  ∀ width cond thenBranch elseBranch, ExpSim width thenBranch → ExpSim width elseBranch →
    ExpSim width (.ite cond thenBranch elseBranch)

/-- A loop simulates when its body does. -/
def Loop.Statement : Prop :=
  ∀ width ty lo hi limit body, ExpSim width body → ExpSim width (.loop ty lo hi limit body)

/-- `break` branches out of the innermost loop. -/
def Brk.Statement : Prop := ∀ width, ExpSim width .brk

/-- `continue` branches to the next iteration of the innermost loop. -/
def Cont.Statement : Prop := ∀ width, ExpSim width .cont

/-- `return` returns words that represent the atom's value. -/
def Ret.Statement : Prop := ∀ width a, ExpSim width (.ret a)

end Millipede.Lower.Sim
