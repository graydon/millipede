module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of values

The terms that compute a value from atoms: an atom itself, the binary, checked and unary
operations on scalars, and the construction of a structure, array or enum value in memory. Each
statement says that the term's lowered code leaves the Core value at the destination. The binary
operations rest on `Lower.binWord_correct` and `Lower.exec_binCode`, and the constructions on
lemmas that `zeroBytes` writes zeros and `copy` moves a value's encoding.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- An atom's value is copied to the destination. -/
def Atom.Statement : Prop := ∀ width a, ExpSim width (.atom a)

/-- A binary operation on scalars leaves its result at the destination. -/
def Bin.Statement : Prop := ∀ width op ty lhs rhs, ExpSim width (.bin op ty lhs rhs)

/-- A checked operation leaves its `Result` at the destination. -/
def Checked.Statement : Prop := ∀ width op ty lhs rhs, ExpSim width (.checked op ty lhs rhs)

/-- A unary operation on a scalar leaves its result at the destination. -/
def Un.Statement : Prop := ∀ width op ty arg, ExpSim width (.un op ty arg)

/-- A structure or array built from atoms is encoded at the destination. -/
def Mk.Statement : Prop := ∀ width ty args, ExpSim width (.mk ty args)

/-- An enum value built from a constructor and a payload atom is encoded at the destination. -/
def Ctor.Statement : Prop := ∀ width ty tag payload, ExpSim width (.ctor ty tag payload)

end Millipede.Lower.Sim
