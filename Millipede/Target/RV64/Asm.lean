module

public import Millipede.Target.RV64.Encode
public import Millipede.Backend.Asm

/-!
# The RISC-V 64 assembler

The assembler gives the bytes of one function in one pass, since every instruction takes four
bytes and a label none. A call becomes `jal ra` with a `jal` relocation against the symbol. A
conditional branch reaches 4 KiB, so in a function of 4 KiB or more every conditional branch
becomes the inverted branch over a `j label`, whose reach is 1 MiB.
-/

@[expose] public section

namespace Millipede.RV64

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

/-- The assembler of RISC-V as a fixed-width assembler, with long branches when `long` holds. -/
def fixedAsm (long : Bool) : Backend.FixedAsm Instr MachInstr where
  name := "rv64"
  size
    | .label _ => 0
    | .branch _ _ _ _ => if long then 2 * instrLength else instrLength
    | _ => instrLength
  label? | .label label => some label | _ => none
  machInstrsAt := machInstrsAt long
  encode := encodeBytes
  relocAt
    | .call symbol, offset => some { offset, symbol, kind := .jal, addend := 0 }
    | _, _ => none

/-- Assemble one function, with long branches when it is 4 KiB or longer with short ones. -/
def assemble (instrs : List Instr) : Except String Backend.AsmOut :=
  (fixedAsm (4096 ≤ ((fixedAsm false).offsets instrs 0).getLastD 0)).assemble instrs

end Millipede.RV64
