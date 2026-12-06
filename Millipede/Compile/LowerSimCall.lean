module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of calls

A call of a Millipede function, a C function or a system call. The lowered code passes the
argument words of `Convention.ofSig`, the callee's Flat meaning realises its Core meaning by
`Callees`, and the statement says that the call leaves the Core result at the destination and
the final values of the exclusive reference and slice arguments in the places they name. A proof
shows that the words represent the passed values, where the call's point of the run being sound
in the sense of `Borrow.NoAlias.Statement` makes the spans apart, and that what the callee leaves outside its spans and the callee's free stack is unchanged, which
keeps `Inv`. A system call rests on `SyscallAgrees` instead.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A call leaves the Core call's result at the destination and its final values in the
arguments' places. -/
def Call.Statement : Prop := ∀ width callee sig args, ExpSim width (.call callee sig args)

end Millipede.Lower.Sim
