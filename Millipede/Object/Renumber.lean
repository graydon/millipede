module

public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# Renumbering the calls of a Lin function

A link places the functions of its modules one after another, so function `g` of a module becomes
function `renumbering g` of the linked program, and every call names the callee's new number.
-/

namespace Millipede.Lin

open Flat (Operand)

/-- The instruction with a call's callee `g` renamed to `renumbering g`. -/
def Instr.ren (renumbering : Nat → Nat) : Instr → Instr
  | .call g args d => .call (renumbering g) args d
  | i => i

/-- The function with every call renamed by `renumbering` and the name `n`, which no step reads. -/
def Fn.renN (renumbering : Nat → Nat) (n : String) (fn : Fn) : Fn :=
  { fn with name := n, code := fn.code.map (Instr.ren renumbering) }

end Millipede.Lin
