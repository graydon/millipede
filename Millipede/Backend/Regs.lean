module

public import Millipede.Compile.LinSyntax

/-!
# The registers a target gives register allocation

Register allocation is written once for every target, against a description of the target's
registers and its C calling convention. The allocator assigns only the registers of
`allocatable`, so scratch registers and the stack and frame pointers never hold a program value,
and a value live across a call goes to a register of `calleeSaved` or to a stack slot. The
convention's argument registers serve it only as a preference for where a parameter lives.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin (Loc)

/-- What register allocation needs to know about a target's registers. This is data, one value
per target. -/
structure RegConv (R : Type) where
  /-- the registers the allocator may assign, the most preferred first -/
  allocatable : List R
  /-- the registers a call keeps, which the callee saves and restores when it writes them -/
  calleeSaved : List R
  /-- the registers a call may leave holding junk -/
  callerSaved : List R
  /-- the registers that carry the first argument words of a call, in order -/
  args : List R
  /-- the registers that carry the result words of a call, in order -/
  results : List R
  /-- the registers the selector reserves for its own patterns, which no value is assigned to -/
  scratch : List R
  /-- the stack pointer and the frame pointer, which no value is assigned to -/
  reserved : List R

variable {R : Type} [DecidableEq R]

/-- Whether a call destroys the word at a location: a caller-saved register loses it, and a
register the call keeps and a stack slot do not. -/
def RegConv.callClobbers (conv : RegConv R) : Loc R → Bool
  | .reg r => conv.callerSaved.contains r
  | .stack _ => false

/-- Whether the allocator may place a value at a location that has to survive calls. -/
def RegConv.keptByCalls (conv : RegConv R) (loc : Loc R) : Bool :=
  !conv.callClobbers loc

/-- Whether a location is one the allocator may assign in a function with `stackSlots` spill
slots: an allocatable register or a spill slot of the frame. -/
def RegConv.assignable (conv : RegConv R) (stackSlots : Nat) : Loc R → Bool
  | .reg r => conv.allocatable.contains r
  | .stack n => decide (n < stackSlots)

end Millipede.Backend
