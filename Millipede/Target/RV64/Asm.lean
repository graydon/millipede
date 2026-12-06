module

public import Millipede.Target.RV64.Encode
public import Millipede.Backend.Asm

/-!
# The RISC-V 64 assembler

The assembler gives the bytes of one function from its instructions. Every instruction takes four
bytes and a label none, except a conditional branch in a long function, so the offset of each
instruction is known before any is encoded, and each jump and branch to a label of the function
is encoded with its offset in one pass. A call of a symbol becomes `jal ra` with a zero offset
and a `jal` relocation against the symbol, which the linker fills with the whole instruction.

A conditional branch reaches 4 KiB either way. A function shorter than 4 KiB therefore has every
label in reach of every branch, and its branches are single instructions. In a longer function
every conditional branch becomes the inverted branch over the next instruction followed by
`j label`, whose reach is 1 MiB, and a function longer than that is refused when a jump does not
encode.
-/

@[expose] public section

namespace Millipede.RV64

/-- The bytes an instruction takes, in a function whose branches are long when `long` holds. -/
def instrBytes (long : Bool) : Instr → Nat
  | .label _ => 0
  | .branch _ _ _ _ => if long then 2 * instrLength else instrLength
  | _ => instrLength

/-- The offset of each instruction from the function's first byte, then the length of the
bytes. -/
def instrOffsets (long : Bool) : List Instr → Nat → List Nat
  | [], start => [start]
  | instr :: rest, start => start :: instrOffsets long rest (start + instrBytes long instr)

/-- The offset of every label of a function. -/
def labelOffsets (long : Bool) (instrs : List Instr) : List Backend.LabelOffset :=
  (instrs.zip (instrOffsets long instrs 0)).filterMap fun (instr, offset) =>
    match instr with
    | .label label => some { label, offset }
    | _ => none

/-- The machine instructions an instruction of a function stands for at `offset`, as its bytes
read before the linker patches a call: a jump or branch reaches its label, a long branch skips
the jump that follows it when its condition fails, a call reads as a call of itself, and a label
stands for none. -/
def machInstrsAt (long : Bool) (labels : List Backend.LabelOffset) (instr : Instr)
    (offset : Nat) : Except String (List MachInstr) :=
  match instr with
  | .label _ => .ok []
  | .j label => do
    let target ← Backend.findLabelOffset labels label
    return [.jalRel .zero ((target : Int) - offset)]
  | .branch cond lhs rhs label => do
    let target ← Backend.findLabelOffset labels label
    if long then
      return [.branchRel cond.invert lhs rhs (2 * instrLength),
              .jalRel .zero ((target : Int) - (offset + instrLength))]
    else return [.branchRel cond lhs rhs ((target : Int) - offset)]
  | .call _ => .ok [.jalRel .ra 0]
  | instr => .ok [.plain instr]

/-- The relocation that an instruction at `offset` asks for, if any. -/
def relocAt (instr : Instr) (offset : Nat) : Option Backend.AsmReloc :=
  match instr with
  | .call symbol => some { offset, symbol, kind := .jal, addend := 0 }
  | _ => none

/-- The length below which every conditional branch of a function reaches every label. -/
def shortReach : Nat := 4096

/-- Assemble one function: emit the word of each instruction and a relocation for each call. A
label defined twice, a branch to an undefined label or out of reach, and an instruction without
an encoding are errors. -/
def assemble (instrs : List Instr) : Except String Backend.AsmOut := do
  let long : Bool := shortReach ≤ (instrOffsets false instrs 0).getLastD 0
  let offsets := instrOffsets long instrs 0
  let labels := labelOffsets long instrs
  if !Backend.labelsDistinct labels then throw "rv64 assembler: a label is defined twice"
  let mut bytes : Array UInt8 := #[]
  let mut relocs : Array Backend.AsmReloc := #[]
  for (instr, offset) in instrs.zip offsets do
    for machInstr in ← machInstrsAt long labels instr offset do
      match encodeBytes machInstr with
      | some word => bytes := bytes ++ word.toArray
      | none => throw s!"rv64 assembler: no encoding for {repr instr}"
    if let some reloc := relocAt instr offset then relocs := relocs.push reloc
  return { bytes := bytes.toList, relocs := relocs.toList, labels, offsets }

end Millipede.RV64
