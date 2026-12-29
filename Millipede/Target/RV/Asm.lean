module

public import Millipede.Target.RV.Encode
public import Millipede.Backend.Asm

/-!
# The shared RISC-V assembler

One-pass fixed-width assembler parameterized by target name, shift-width flag, and load/store
patterns.
-/

namespace Millipede.RV

/-- The machine instructions an instruction stands for at `offset` before the linker patches a
call: a jump or branch reaches its label, a long branch skips a jump, a call calls itself, and a
label stands for none. -/
@[expose]
public def machInstrsAt {W : Type} (long : Bool) (labels : List Backend.LabelOffset)
    (instr : Instr W) (offset : Nat) : Except String (List (MachInstr W)) :=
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
    else
      return [.branchRel cond lhs rhs ((target : Int) - offset)]
  | .call _ => .ok [.jalRel .ra 0]
  | instr => .ok [.plain instr]

/-- The assembler of RISC-V as a fixed-width assembler, with long branches when `long` holds. -/
@[expose]
public def fixedAsmWith {W : Type} (name : String) (shamt6 : Bool)
    (loadPat storePat : W → BitVec 32) (long : Bool) : Backend.FixedAsm (Instr W) (MachInstr W)
    where
  name := name
  size
    | .label _ => 0
    | .branch _ _ _ _ => if long then 2 * instrLength else instrLength
    | _ => instrLength
  label?
    | .label label => some label
    | _ => none
  machInstrsAt := machInstrsAt long
  encode := encodeBytesWith shamt6 loadPat storePat
  relocAt
    | .call symbol, offset => some { offset, symbol, kind := .jal, addend := 0 }
    | _, _ => none

/-- Assemble one function, with long branches when it is 4 KiB or longer with short ones. -/
@[expose]
public def assembleWith {W : Type} [Repr (Instr W)] (name : String) (shamt6 : Bool)
    (loadPat storePat : W → BitVec 32) (instrs : List (Instr W)) : Except String Backend.AsmOut :=
  let shortAsm := fixedAsmWith name shamt6 loadPat storePat false
  (fixedAsmWith name shamt6 loadPat storePat
        (4096 ≤ (shortAsm.offsets instrs 0).getLastD 0)).assemble
    instrs

end Millipede.RV
