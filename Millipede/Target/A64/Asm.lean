module

public import Millipede.Target.A64.Encode
public import Millipede.Backend.Asm

/-!
# The AArch64 assembler

The assembler gives the bytes of one function from its instructions. Every instruction takes four
bytes and a label none, so the offset of each instruction is known before any is encoded, and
each branch to a label of the function is encoded with its offset in one pass. A call of a symbol
becomes `bl` with a zero offset and a `call26` relocation against the symbol, which the linker
fills with the whole instruction.
-/

@[expose] public section

namespace Millipede.A64

/-- The machine instruction an instruction of a function stands for at `offset`, as its bytes
read before the linker patches a call: a branch reaches its label, a call reads as a call of
itself, and a label stands for none. -/
def machInstrAt (labels : List Backend.LabelOffset) (instr : Instr) (offset : Nat) :
    Except String (List MachInstr) :=
  match instr with
  | .label _ => .ok []
  | .b label => do
    let target ← Backend.findLabelOffset labels label
    return [.bRel ((target : Int) - offset)]
  | .bcond cond label => do
    let target ← Backend.findLabelOffset labels label
    return [.bcondRel cond ((target : Int) - offset)]
  | .bl _ => .ok [.blRel 0]
  | instr => .ok [.plain instr]

/-- The assembler of AArch64 as a fixed-width assembler. -/
def fixedAsm : Backend.FixedAsm Instr MachInstr where
  name := "a64"
  size | .label _ => 0 | _ => instrLength
  label? | .label label => some label | _ => none
  machInstrsAt := machInstrAt
  encode := encodeBytes
  relocAt
    | .bl symbol, offset => some { offset, symbol, kind := .call26, addend := 0 }
    | _, _ => none

/-- Assemble one function: emit the word of each instruction and a relocation for each call. -/
def assemble (instrs : List Instr) : Except String Backend.AsmOut := fixedAsm.assemble instrs

end Millipede.A64
