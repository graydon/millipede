module

public import Millipede.Compile.LowerSimInv

/-!
# The simulation of places

The terms that resolve a place and use it without changing memory: reading a place, borrowing
one or two places, slicing an array or slice, and taking a length. `lower` resolves a place with
`resolvePlace` to a slot, two slots or an address in a slot plus an offset, and each statement
says that the term's lowered code computes the Core value at that location. The common lemma a
proof of these needs is that `resolvePlace`'s code leaves the address `addrIn` gives the path
`Place.resolve` finds.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Reading a place copies the value at its path to the destination. -/
def Read.Statement : Prop := ∀ width p, ExpSim width (.read p)

/-- A borrow of a place puts the address of its path in the destination. -/
def Borrow.Statement : Prop := ∀ width exclusive p, ExpSim width (.borrow exclusive p)

/-- A double borrow puts the addresses of both paths in the destination. -/
def Borrow2.Statement : Prop := ∀ width p q, ExpSim width (.borrow2 p q)

/-- A slice puts the address of its first element and its length in the destination. -/
def Slice.Statement : Prop := ∀ width exclusive p lo hi, ExpSim width (.slice exclusive p lo hi)

/-- The length of an array or slice place is put in the destination. -/
def Len.Statement : Prop := ∀ width p, ExpSim width (.len p)

end Millipede.Lower.Sim
