module

public import Millipede.Compile.LinSyntax

/-!
# The registers a target gives register allocation

Register allocation is written once, against a description of the target's registers and its C
calling convention. The allocator assigns only the registers of `allocatable`, and a value live
across a call goes to a register of `calleeSaved` or to a stack slot.
-/

namespace Millipede.Backend

open Millipede.Lin (Loc)

/-- What register allocation needs to know of a target's registers. This is data. -/
public structure RegConv (R : Type) where
  /-- the registers the allocator may assign, the most preferred first -/
  allocatable : List R
  /-- the registers a call keeps, which the callee saves and restores when it writes them -/
  calleeSaved : List R
  /-- the registers a call may leave holding junk -/
  callerSaved : List R
  /-- the registers that carry the first argument words of a call, in order -/
  args : List R
  /-- the registers that carry the first argument words of a call whose result goes through a
  hidden pointer, the pointer first, when the convention calls such a function its own way: when it
  passes the pointer otherwise than an ordinary call's first word, or does not give it back -/
  hiddenArgs : Option (List R) := none
  /-- the registers that carry the result words of a call, in order -/
  results : List R
  /-- the registers the selector reserves for its own patterns, which no value is assigned to -/
  scratch : List R
  /-- the stack pointer and the frame pointer, which no value is assigned to -/
  reserved : List R
  /-- whether the selector takes Lin's indexed loads and stores, so the backend makes them -/
  indexed : Bool := false
  /-- whether the selector takes 32-bit rotates (`Flat.BinOp.rol32`), so the optimiser fuses them -/
  hasRot : Bool := false

variable {R : Type} [DecidableEq R]

/-- The registers that carry the first argument words of a call of a function whose result goes
through a hidden pointer, `true`, or not, `false`. -/
@[expose] public def RegConv.argRegs (conv : RegConv R) : Bool → List R
  | true => conv.hiddenArgs.getD conv.args
  | false => conv.args

omit [DecidableEq R] in
/-- A call that the convention does not make its own way takes its words in the ordinary
argument registers. -/
public theorem RegConv.argRegs_ordinary (conv : RegConv R) {hiddenResult : Bool}
    (ordinary : conv.hiddenArgs.isSome → hiddenResult = false) :
    conv.argRegs hiddenResult = conv.argRegs false := by
  cases hiddenResult
  · rfl
  · cases h : conv.hiddenArgs
    · simp [argRegs, h]
    · simp [h] at ordinary

omit [DecidableEq R] in
/-- A call whose result goes through a hidden pointer takes its words in the registers
`hiddenArgs` gives, when it gives some. -/
public theorem RegConv.argRegs_hidden (conv : RegConv R) {regs : List R}
    (h : conv.hiddenArgs = some regs) : conv.argRegs true = regs := by simp [argRegs, h]

/-- Whether a call destroys the word at a location: a caller-saved register loses it, and a
register the call keeps and a stack slot do not. -/
@[expose] public def RegConv.callClobbers (conv : RegConv R) : Loc R → Bool
  | .reg r => conv.callerSaved.contains r
  | .stack _ => false

/-- Whether the allocator may place a value at a location that has to survive calls. -/
@[expose] public def RegConv.keptByCalls (conv : RegConv R) (loc : Loc R) : Bool :=
  !conv.callClobbers loc

/-- Whether a location is one the allocator may assign in a function with `stackSlots` spill
slots: an allocatable register or a spill slot of the frame. -/
public def RegConv.assignable (conv : RegConv R) (stackSlots : Nat) : Loc R → Bool
  | .reg r => conv.allocatable.contains r
  | .stack n => decide (n < stackSlots)

end Millipede.Backend
