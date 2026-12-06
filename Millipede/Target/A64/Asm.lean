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

/-- The offset of each instruction from the function's first byte, then the length of the
bytes. -/
def instrOffsets : List Instr → Nat → List Nat
  | [], start => [start]
  | .label _ :: rest, start => start :: instrOffsets rest start
  | _ :: rest, start => start :: instrOffsets rest (start + instrLength)

/-- The offset of every label of a function. -/
def labelOffsets (instrs : List Instr) : List Backend.LabelOffset :=
  (instrs.zip (instrOffsets instrs 0)).filterMap fun (instr, offset) =>
    match instr with
    | .label label => some { label, offset }
    | _ => none

/-- The machine instruction an instruction of a function stands for at `offset`, as its bytes
read before the linker patches a call: a branch reaches its label, a call reads as a call of
itself, and a label stands for none. -/
def machInstrAt (labels : List Backend.LabelOffset) (instr : Instr) (offset : Nat) :
    Except String (Option MachInstr) :=
  match instr with
  | .label _ => .ok none
  | .b label => do
    let target ← Backend.findLabelOffset labels label
    return some (.bRel ((target : Int) - offset))
  | .bcond cond label => do
    let target ← Backend.findLabelOffset labels label
    return some (.bcondRel cond ((target : Int) - offset))
  | .bl _ => .ok (some (.blRel 0))
  | instr => .ok (some (.plain instr))

/-- The relocation that an instruction at `offset` asks for, if any. -/
def relocAt (instr : Instr) (offset : Nat) : Option Backend.AsmReloc :=
  match instr with
  | .bl symbol => some { offset, symbol, kind := .call26, addend := 0 }
  | _ => none

/-- Assemble one function: emit the word of each instruction and a relocation for each call. A
label defined twice, a branch to an undefined label or out of reach, and an instruction without
an encoding are errors. -/
def assemble (instrs : List Instr) : Except String Backend.AsmOut := do
  let offsets := instrOffsets instrs 0
  let labels := labelOffsets instrs
  if !Backend.labelsDistinct labels then throw "a64 assembler: a label is defined twice"
  let mut bytes : Array UInt8 := #[]
  let mut relocs : Array Backend.AsmReloc := #[]
  for (instr, offset) in instrs.zip offsets do
    match ← machInstrAt labels instr offset with
    | none => pure ()
    | some machInstr =>
      match encodeBytes machInstr with
      | some word => bytes := bytes ++ word.toArray
      | none => throw s!"a64 assembler: no encoding for {repr instr}"
    if let some reloc := relocAt instr offset then relocs := relocs.push reloc
  return { bytes := bytes.toList, relocs := relocs.toList, labels, offsets }

end Millipede.A64
