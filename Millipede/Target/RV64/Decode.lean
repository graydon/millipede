module

public import Millipede.Target.RV64.Encode

/-!
# The RISC-V 64 decoder

The decoder reads one machine instruction from a word. It finds the form whose pattern the word
holds in the bits the form fixes, as the form table `Form.table` lists them, and reads the form's
fields, gathering a scattered immediate back into one number. No two forms of the subset can
match one word, which `Form.all_apart` checks, so the order of `Form.all` does not matter. The
decoder accepts exactly the words the encoder in `Millipede.Target.RV64.Encode` gives and refuses
every other word, so the semantics in `Millipede.Target.RV64.Sem` is stuck on an instruction
outside the subset. `Millipede.Target.RV64.RoundTrip` proves that decoding the word of an encoded
instruction gives the instruction back.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (readWord)

/-- The register with a five-bit field. -/
def Reg.ofBits (field : BitVec 5) : Reg := Reg.ofNum field.toNat

/-- The `rd` field. -/
def rdOf (word : BitVec 32) : BitVec 5 := word.extractLsb' 7 5
/-- The `rs1` field. -/
def rs1Of (word : BitVec 32) : BitVec 5 := word.extractLsb' 15 5
/-- The `rs2` field. -/
def rs2Of (word : BitVec 32) : BitVec 5 := word.extractLsb' 20 5
/-- The immediate of shape I. -/
def iImmOf (word : BitVec 32) : BitVec 12 := word.extractLsb' 20 12
/-- The amount of a shift. -/
def shamtOf (word : BitVec 32) : BitVec 6 := word.extractLsb' 20 6
/-- The immediate of shape U. -/
def uImmOf (word : BitVec 32) : BitVec 20 := word.extractLsb' 12 20
/-- The immediate of shape S, gathered from bits 25 to 31 and 7 to 11. -/
def sImmOf (word : BitVec 32) : BitVec 12 := word.extractLsb' 25 7 ++ word.extractLsb' 7 5
/-- The offset in halfwords of shape B, gathered from bits 31, 7, 25 to 30 and 8 to 11. -/
def bImmOf (word : BitVec 32) : BitVec 12 :=
  word.extractLsb' 31 1 ++ word.extractLsb' 7 1 ++ word.extractLsb' 25 6 ++ word.extractLsb' 8 4
/-- The offset in halfwords of shape J, gathered from bits 31, 12 to 19, 20 and 21 to 30. -/
def jImmOf (word : BitVec 32) : BitVec 20 :=
  word.extractLsb' 31 1 ++ word.extractLsb' 12 8 ++ word.extractLsb' 20 1 ++ word.extractLsb' 21 10

/-- A register operation from the three register fields of a word. -/
def readReg (op : RegOp) (word : BitVec 32) : MachInstr :=
  .plain (.reg op (Reg.ofBits (rdOf word)) (Reg.ofBits (rs1Of word)) (Reg.ofBits (rs2Of word)))

/-- An immediate operation from the fields of a word. -/
def readImm (op : ImmOp) (word : BitVec 32) : MachInstr :=
  .plain (.imm op (Reg.ofBits (rdOf word)) (Reg.ofBits (rs1Of word)) (iImmOf word).toInt)

/-- A load of a width from the fields of a word. -/
def readLoad (width : Flat.Width) (word : BitVec 32) : MachInstr :=
  .plain (.load width (Reg.ofBits (rdOf word)) (Reg.ofBits (rs1Of word)) (iImmOf word).toInt)

/-- A store of a width from the fields of a word. -/
def readStore (width : Flat.Width) (word : BitVec 32) : MachInstr :=
  .plain (.store width (Reg.ofBits (rs2Of word)) (Reg.ofBits (rs1Of word)) (sImmOf word).toInt)

/-- A branch on a condition from the fields of a word. -/
def readBranch (cond : Cond) (word : BitVec 32) : MachInstr :=
  .branchRel cond (Reg.ofBits (rs1Of word)) (Reg.ofBits (rs2Of word)) (2 * (bImmOf word).toInt)

/-- The instruction a word of a form holds, read from its fields. -/
def Form.read (form : Form) (word : BitVec 32) : MachInstr :=
  match form with
  | .add => readReg .add word
  | .sub => readReg .sub word
  | .and => readReg .and word
  | .or => readReg .or word
  | .xor => readReg .xor word
  | .sll => readReg .sll word
  | .srl => readReg .srl word
  | .sltu => readReg .sltu word
  | .mul => readReg .mul word
  | .divu => readReg .divu word
  | .remu => readReg .remu word
  | .addi => readImm .addi word
  | .xori => readImm .xori word
  | .sltiu => readImm .sltiu word
  | .slli => .plain (.slli (Reg.ofBits (rdOf word)) (Reg.ofBits (rs1Of word)) (shamtOf word).toNat)
  | .lui => .plain (.lui (Reg.ofBits (rdOf word)) (uImmOf word).toInt)
  | .lbu => readLoad .w1 word
  | .lhu => readLoad .w2 word
  | .lwu => readLoad .w4 word
  | .ld => readLoad .w8 word
  | .sb => readStore .w1 word
  | .sh => readStore .w2 word
  | .sw => readStore .w4 word
  | .sd => readStore .w8 word
  | .beq => readBranch .eq word
  | .bne => readBranch .ne word
  | .bltu => readBranch .ltu word
  | .bgeu => readBranch .geu word
  | .jal => .jalRel (Reg.ofBits (rdOf word)) (2 * (jImmOf word).toInt)
  | .ret => .plain .ret
  | .ecall => .plain .ecall

/-- The forms of the subset with their patterns and masks. -/
def Form.table : Backend.FormTable Form :=
  { forms := Form.all, pattern := Form.pattern, mask := Form.mask }

/-- Decode one word: the instruction of the form it matches, if any. -/
def decodeWord (word : BitVec 32) : Option MachInstr :=
  (Form.table.find? word).map (·.read word)

/-- Decode the instruction at the front of `bytes`. -/
def decode (bytes : List UInt8) : Option MachInstr :=
  (readWord bytes).bind decodeWord

end Millipede.RV64
