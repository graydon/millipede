module

public import Millipede.Target.X64.Sem

/-!
# Running a pattern

`stepCode` runs one instruction of a list as the machine runs it, without encoding it.
-/

namespace Millipede.X64

/-- The index of the first `label l` in a list of instructions. -/
@[expose] public def labelIndex (code : List Instr) (l : Nat) : Option Nat :=
  code.findIdx? (· == .label l)

/-- The next instruction's index and the state after a step of `stepCode`. This is data. -/
public structure CodeStep where
  /-- the index of the next instruction -/
  pc : Nat
  /-- the state after the step -/
  state : MachState

/-- Run the instruction at index `pc` of `code`: a plain one as `execPlain` gives it, a label as
nothing, and a jump to its label's index; `none` when stuck and at a call, system call or return. -/
@[expose] public def stepCode (code : List Instr) (pc : Nat) (state : MachState) : Option CodeStep :=
  match code[pc]? with
  | none => none
  | some (.label _) => some { pc := pc + 1, state }
  | some (.jmp l) => (labelIndex code l).map fun target => { pc := target, state }
  | some (.jcc c l) =>
    (c.eval state.flags).bind fun holds =>
      if holds then (labelIndex code l).map fun target => { pc := target, state }
      else some { pc := pc + 1, state }
  | some .ret => none
  | some instr => (execPlain state state.rip instr).map fun next => { pc := pc + 1, state := next }

end Millipede.X64
