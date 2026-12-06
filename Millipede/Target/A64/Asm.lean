module

public import Millipede.Target.A64.Encode
public import Millipede.Backend.Asm

/-!
# The AArch64 assembler

The assembler gives the bytes of one function in one pass, since every instruction takes four
bytes and a label none. A call becomes `bl` with a `call26` relocation against the symbol.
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
