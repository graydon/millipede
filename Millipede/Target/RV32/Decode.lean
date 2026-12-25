module

public import Millipede.Target.RV32.Encode

/-!
# The RISC-V 32 decoder

The decoder finds the form of `Form.table` whose pattern a word holds and reads its fields,
gathering a scattered immediate back into one number. A word no form matches decodes to nothing.
-/

namespace Millipede.RV32

open Millipede.Backend (readWord)

/-- The register with a five-bit field. -/
@[expose] public def Reg.ofBits (field : BitVec 5) : Reg :=
  Reg.ofNum field.toNat

/-- The `rd` field. -/
@[expose] public def rdOf (word : BitVec 32) : BitVec 5 :=
  word.extractLsb' 7 5

/-- The `rs1` field. -/
@[expose] public def rs1Of (word : BitVec 32) : BitVec 5 :=
  word.extractLsb' 15 5

/-- The `rs2` field. -/
@[expose] public def rs2Of (word : BitVec 32) : BitVec 5 :=
  word.extractLsb' 20 5

/-- The immediate of shape I. -/
@[expose] public def iImmOf (word : BitVec 32) : BitVec 12 :=
  word.extractLsb' 20 12

/-- The amount of a 32-bit shift. -/
@[expose] public def shamtOf (word : BitVec 32) : BitVec 5 :=
  word.extractLsb' 20 5

/-- The immediate of shape U. -/
@[expose] public def uImmOf (word : BitVec 32) : BitVec 20 :=
  word.extractLsb' 12 20

/-- The immediate of shape S, gathered from bits 25 to 31 and 7 to 11. -/
@[expose] public def sImmOf (word : BitVec 32) : BitVec 12 :=
  word.extractLsb' 25 7 ++ word.extractLsb' 7 5

/-- The offset in halfwords of shape B, gathered from bits 31, 7, 25 to 30 and 8 to 11. -/
@[expose] public def bImmOf (word : BitVec 32) : BitVec 12 :=
  word.extractLsb' 31 1 ++ word.extractLsb' 7 1 ++ word.extractLsb' 25 6 ++ word.extractLsb' 8 4

/-- The offset in halfwords of shape J, gathered from bits 31, 12 to 19, 20 and 21 to 30. -/
@[expose] public def jImmOf (word : BitVec 32) : BitVec 20 :=
  word.extractLsb' 31 1 ++ word.extractLsb' 12 8 ++ word.extractLsb' 20 1 ++ word.extractLsb' 21 10

/-- The instruction a word of a form holds, read from its fields. -/
@[expose] public def Form.read (form : Form) (word : BitVec 32) : MachInstr :=
  let rd := Reg.ofBits (rdOf word)
  let rs1 := Reg.ofBits (rs1Of word)
  let rs2 := Reg.ofBits (rs2Of word)
  match form with
  | .reg op => .plain (.reg op rd rs1 rs2)
  | .imm op => .plain (.imm op rd rs1 (iImmOf word).toInt)
  | .slli => .plain (.slli rd rs1 (shamtOf word).toNat)
  | .lui => .plain (.lui rd (uImmOf word).toInt)
  | .load width => .plain (.load width rd rs1 (iImmOf word).toInt)
  | .store width => .plain (.store width rs2 rs1 (sImmOf word).toInt)
  | .branch cond => .branchRel cond rs1 rs2 (2 * (bImmOf word).toInt)
  | .jal => .jalRel rd (2 * (jImmOf word).toInt)
  | .ret => .plain .ret
  | .ecall => .plain .ecall

/-- The forms of the subset with their patterns and masks. -/
@[expose] public def Form.table : Backend.FormTable Form :=
  { forms := Form.all, pattern := Form.pattern, mask := Form.mask }

/-- Decode one word: the instruction of the form it matches, if any. -/
@[expose] public def decodeWord (word : BitVec 32) : Option MachInstr :=
  (Form.table.find? word).map (·.read word)

/-- Decode the instruction at the front of `bytes`. -/
@[expose] public def decode (bytes : List UInt8) : Option MachInstr :=
  (readWord bytes).bind decodeWord

end Millipede.RV32
