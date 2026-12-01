module

public import Millipede.Link.OpenLin

@[expose] public section

/-!
# The open Flat semantics of a module

A module's Flat code calls an imported function by a call statement that names it. The open Flat
semantics runs such a call in one step by the import's meaning, as the open Lin semantics `osem`
does: the step writes the meaning's result words to the caller's destination slots, takes the
memory and the world from the meaning's outcome, and advances the clock by the import's cost. The
import map is keyed by the function's name, because a Flat call carries its callee's name and
body but not the number of the Lin function it becomes, and hoisting gives each name one function
of the table. Every other state steps by Flat's `exec1`, so the open step copies no rule of the
closed one, and with no imports it is the closed step.

Theorem map:
- `impCall_none`: with no imports, no state is at a call of an import.
- `onext_closed` and `onextN_closed`: with no imports, the open step and its iterate are Flat's
  `next` and `nextN`, from `impCall_none`.
- `onext_exec1` and `onext_imp`: a running state that is not at a call of an import steps by
  `exec1`, and one that is steps by the import's meaning (`Imp.flatExec`).
-/

namespace Millipede.Comp.X64

open Flat (Operand Frame Heap Stmt)

/-- The import called by the statement that state `s` runs next, with the call's argument
operands and destination slot, when that statement is a call of a function that `imps` names as
an import. -/
def impCall (imps : String → Option Imp) (s : Flat.State) : Option (Imp × List Operand × Nat) :=
  match s.cur with
  | .call name _ _ _ _ args d => (imps name).map fun im => (im, args, d)
  | _ => none

/-- The call of import `im` with argument operands `args` and destination `d` from Flat state `s`,
in one step, with the region base `D`. It finishes the call statement, writes the outcome's result
words from slot `d`, takes the outcome's memory and world, and adds the import's cost to the
clock, as `Imp.exec` does in Lin. -/
def Imp.flatExec (im : Imp) (D : UInt64) (oracle : Oracle) (args : List Operand) (d : Nat)
    (s : Flat.State) : Flat.State :=
  let vs := args.map (Operand.eval s.frame)
  let o := im.mean oracle D vs s.mem s.world
  { s with cur := .skip, frame := s.frame.writes d o.rets, mem := o.bytes, world := o.world,
           clock := s.clock + im.cost oracle D vs s.mem s.world }

/-- One transition of the open Flat semantics with the imports `imps` by name: a halted state
stutters, a call of an import runs its meaning, and every other state steps as in Flat. -/
def onext (costModel : CostModel) (D : UInt64) (imps : String → Option Imp) (oracle : Oracle)
    (s : Flat.State) : Flat.State :=
  if s.world.halted then s
  else
    match impCall imps s with
    | some (im, args, d) => im.flatExec D oracle args d s
    | none => Flat.exec1 costModel D oracle s

/-- `n` transitions of the open Flat semantics. -/
def onextN (costModel : CostModel) (D : UInt64) (imps : String → Option Imp) (oracle : Oracle) :
    Nat → Flat.State → Flat.State
  | 0, s => s
  | n + 1, s => onextN costModel D imps oracle n (onext costModel D imps oracle s)

/-- With no imports, no state is at a call of an import. -/
theorem impCall_none (s : Flat.State) : impCall (fun _ => none) s = none := by
  unfold impCall; split <;> rfl

/-- With no imports, the open Flat step is Flat's step. -/
theorem onext_closed (costModel : CostModel) (D : UInt64) (oracle : Oracle) (s : Flat.State) :
    onext costModel D (fun _ => none) oracle s = Flat.next costModel D oracle s := by
  simp only [onext, impCall_none, Flat.next]

/-- With no imports, `n` open Flat steps are `n` Flat steps. -/
theorem onextN_closed (costModel : CostModel) (D : UInt64) (oracle : Oracle) :
    ∀ (n : Nat) (s : Flat.State),
      onextN costModel D (fun _ => none) oracle n s = Flat.nextN costModel D oracle n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [onextN, Flat.nextN, onext_closed, onextN_closed costModel D oracle n]

/-- A running state that is not at a call of an import steps as in Flat. -/
theorem onext_exec1 {costModel : CostModel} {D : UInt64} {imps : String → Option Imp}
    {oracle : Oracle} {s : Flat.State} (hw : s.world.halted = false) (hc : impCall imps s = none) :
    onext costModel D imps oracle s = Flat.exec1 costModel D oracle s := by
  simp only [onext, hw, hc, Bool.false_eq_true, ite_false]

/-- A running state at a call of import `im` steps by the import's meaning. -/
theorem onext_imp {costModel : CostModel} {D : UInt64} {imps : String → Option Imp}
    {oracle : Oracle} {s : Flat.State} {im : Imp} {args : List Operand} {d : Nat}
    (hw : s.world.halted = false) (hc : impCall imps s = some (im, args, d)) :
    onext costModel D imps oracle s = im.flatExec D oracle args d s := by
  simp only [onext, hw, hc, Bool.false_eq_true, ite_false]

end Millipede.Comp.X64
