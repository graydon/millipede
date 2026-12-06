module

public import Millipede.Target.X64.Sem
public import Millipede.Target.X64.Patterns

/-!
# Running a pattern

`stepCode` runs one machine instruction of a list as the machine model runs it, without encoding
it, so a pattern of the selector can be proved on its own. A plain instruction takes the effect
`execPlain` gives it, a label does nothing, and a jump goes to the label's index in the list; a
call, a system call or a return is outside it. `Millipede.X64.assembledRuns` proves that running
the assembled bytes of a function on the machine steps as `stepCode` does on its instructions.

The rest of the file reads the value of a spot in a machine state, which the proofs of the
patterns use.
-/

@[expose] public section

namespace Millipede.X64

/-- The index of the first `label l` in a list of instructions. -/
def labelIndex (code : List Instr) (l : Nat) : Option Nat :=
  code.findIdx? (· == .label l)

/-- Where one step of `stepCode` leaves a run: the index of the next instruction and the state.
This is data. -/
structure CodeStep where
  /-- the index of the next instruction -/
  pc : Nat
  /-- the state after the step -/
  state : MachState

/-- Run the instruction at index `pc` of `code`: a plain instruction as `execPlain` gives it,
leaving `rip` as it is, a label as nothing, and a jump to the index of its label. It is `none`
when the index is past the code, the instruction is stuck, a jump's label is missing, or the
instruction is a call, a system call or a return. -/
def stepCode (code : List Instr) (pc : Nat) (state : MachState) : Option CodeStep :=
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

/-- The word at a spot, or `none` when its register is undefined or its memory unreadable. -/
def MachState.spotValue (state : MachState) : Spot → Option (BitVec 64)
  | .reg r => state.regs r
  | .mem m => state.load 8 m

/-- The word a source denotes, an immediate taken modulo `2^64`. -/
def MachState.srcValue (state : MachState) : Src → Option (BitVec 64)
  | .loc spot => state.spotValue spot
  | .imm value => some (BitVec.ofNat 64 value)

end Millipede.X64
