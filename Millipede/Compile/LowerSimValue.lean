module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of values

The terms that build a value in memory from atoms: a structure, an array or an enum value. Each
statement says that the term's lowered code leaves the Core value at the destination, and a proof
rests on lemmas that `zeroBytes` writes zeros and `copy` moves a value's encoding.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A structure or array built from atoms is encoded at the destination. -/
def Mk.Statement : Prop := ∀ width ty args, ExpSim width (.mk ty args)

/-- An enum value built from a constructor and a payload atom is encoded at the destination. -/
def Ctor.Statement : Prop := ∀ width ty tag payload, ExpSim width (.ctor ty tag payload)

end Millipede.Lower.Sim
