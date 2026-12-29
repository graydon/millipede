module

public import Millipede.Target.A64.Encode

/-!
# The AArch64 decoder

The decoder finds the form of `Form.table` whose pattern a word holds and reads its fields. A word
that no form matches, or whose field holds a value the subset lacks, decodes to nothing.
-/

namespace Millipede.A64

open Millipede.Backend (readWord)

/-- The register with a five-bit field where the form reads 31 as `sp`. -/
@[expose]
public def Reg.ofSp (field : BitVec 5) : Reg :=
  Reg.ofNum field.toNat

/-- The register with a five-bit field where the form reads 31 as `xzr`, which no `Reg` is. -/
@[expose]
public def Reg.ofGp (field : BitVec 5) : Option Reg :=
  if field.toNat = 31 then none else some (Reg.ofNum field.toNat)

/-- The five-bit field at bit `pos` of a word. -/
@[expose]
public def field5 (word : BitVec 32) (pos : Nat) : BitVec 5 :=
  word.extractLsb' pos 5

/-- The `rd` field. -/
@[expose]
public def rdOf (word : BitVec 32) : BitVec 5 :=
  field5 word 0

/-- The `rn` field. -/
@[expose]
public def rnOf (word : BitVec 32) : BitVec 5 :=
  field5 word 5

/-- The `ra` field. -/
@[expose]
public def raOf (word : BitVec 32) : BitVec 5 :=
  field5 word 10

/-- The `rm` field. -/
@[expose]
public def rmOf (word : BitVec 32) : BitVec 5 :=
  field5 word 16

/-- The shift bit `S` at bit 12. -/
@[expose]
public def sOf (word : BitVec 32) : BitVec 1 :=
  word.extractLsb' 12 1

/-- The 12-bit immediate at bit 10. -/
@[expose]
public def imm12Of (word : BitVec 32) : BitVec 12 :=
  word.extractLsb' 10 12

/-- The 16-bit immediate at bit 5. -/
@[expose]
public def imm16Of (word : BitVec 32) : BitVec 16 :=
  word.extractLsb' 5 16

/-- The 2-bit shift at bit 21. -/
@[expose]
public def hwOf (word : BitVec 32) : BitVec 2 :=
  word.extractLsb' 21 2

/-- The condition at bit 12. -/
@[expose]
public def csetCondOf (word : BitVec 32) : BitVec 4 :=
  word.extractLsb' 12 4

/-- The 26-bit word offset at bit 0. -/
@[expose]
public def imm26Of (word : BitVec 32) : BitVec 26 :=
  word.extractLsb' 0 26

/-- The condition at bit 0. -/
@[expose]
public def bcondCondOf (word : BitVec 32) : BitVec 4 :=
  word.extractLsb' 0 4

/-- The 19-bit word offset at bit 5. -/
@[expose]
public def imm19Of (word : BitVec 32) : BitVec 19 :=
  word.extractLsb' 5 19

/-- The condition that a `cset` word tests, whose field holds the inverted condition. -/
@[expose]
public def csetCond (field : BitVec 4) : Option Cond :=
  (Cond.ofCode field.toNat).map Cond.invert

/-- The instruction a word of a form holds, or `none` for a field value the subset lacks. -/
@[expose]
public def Form.read (form : Form) (word : BitVec 32) : Option MachInstr :=
  match form with
  | .reg op => do
    pure
        (.plain
          (.reg op (← Reg.ofGp (rdOf word)) (← Reg.ofGp (rnOf word)) (← Reg.ofGp (rmOf word))))
  | .mvn => do
    pure (.plain (.mvn (← Reg.ofGp (rdOf word)) (← Reg.ofGp (rmOf word))))
  | .msub => do
    pure
        (.plain
          (.msub (← Reg.ofGp (rdOf word)) (← Reg.ofGp (rnOf word)) (← Reg.ofGp (rmOf word))
            (← Reg.ofGp (raOf word))))
  | .addImm =>
    some (.plain (.addImm (Reg.ofSp (rdOf word)) (Reg.ofSp (rnOf word)) (imm12Of word).toNat))
  | .subImm =>
    some (.plain (.subImm (Reg.ofSp (rdOf word)) (Reg.ofSp (rnOf word)) (imm12Of word).toNat))
  | .cmp => do
    pure (.plain (.cmp (← Reg.ofGp (rnOf word)) (← Reg.ofGp (rmOf word))))
  | .cmpImm => some (.plain (.cmpImm (Reg.ofSp (rnOf word)) (imm12Of word).toNat))
  | .movz => do
    pure (.plain (.movz (← Reg.ofGp (rdOf word)) (imm16Of word).toNat (hwOf word).toNat))
  | .movk => do
    pure (.plain (.movk (← Reg.ofGp (rdOf word)) (imm16Of word).toNat (hwOf word).toNat))
  | .cset => do
    pure (.plain (.cset (← Reg.ofGp (rdOf word)) (← csetCond (csetCondOf word))))
  | .ldr width => do
    pure
        (.plain
          (.ldr width (← Reg.ofGp (rdOf word)) (Reg.ofSp (rnOf word))
            ((imm12Of word).toNat * width.bytes)))
  | .str width => do
    pure
        (.plain
          (.str width (← Reg.ofGp (rdOf word)) (Reg.ofSp (rnOf word))
            ((imm12Of word).toNat * width.bytes)))
  | .ldrIdx width => do
    pure
        (.plain
          (.ldrIdx width (← Reg.ofGp (rdOf word)) (Reg.ofSp (rnOf word)) (← Reg.ofGp (rmOf word))
            ((sOf word) == 1)))
  | .strIdx width => do
    pure
        (.plain
          (.strIdx width (← Reg.ofGp (rdOf word)) (Reg.ofSp (rnOf word)) (← Reg.ofGp (rmOf word))
            ((sOf word) == 1)))
  | .b => some (.bRel (4 * (imm26Of word).toInt))
  | .bcond => do
    pure (.bcondRel (← Cond.ofCode (bcondCondOf word).toNat) (4 * (imm19Of word).toInt))
  | .bl => some (.blRel (4 * (imm26Of word).toInt))
  | .ret => some (.plain .ret)
  | .svc => some (.plain .svc)

/-- The forms of the subset with their patterns and masks. -/
@[expose]
public def Form.table : Backend.FormTable Form :=
  { forms := Form.all, pattern := Form.pattern, mask := Form.mask }

/-- Decode one word: the instruction of the form it matches, if any. -/
@[expose]
public def decodeWord (word : BitVec 32) : Option MachInstr :=
  (Form.table.find? word).bind (·.read word)

/-- Decode the instruction at the front of `bytes`. -/
@[expose]
public def decode (bytes : List UInt8) : Option MachInstr :=
  (readWord bytes).bind decodeWord

end Millipede.A64
