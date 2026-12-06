module

public import Millipede.Target.A64.Encode

/-!
# The AArch64 decoder

The decoder reads one machine instruction from a word. It finds the form whose pattern the word
holds in the bits the form fixes, and reads the form's fields. No two forms of the subset can
match one word, which `Form.all_apart` checks, so the order of `Form.all` does not matter. The
decoder accepts exactly the words the encoder in `Millipede.Target.A64.Encode` gives and refuses
every other word, so the semantics in `Millipede.Target.A64.Sem` is stuck on an instruction
outside the subset. `Millipede.Target.A64.RoundTrip` proves that decoding the word of an encoded
instruction gives the instruction back.
-/

@[expose] public section

namespace Millipede.A64

/-- The register with a five-bit field where the form reads 31 as `sp`. -/
def Reg.ofSp (field : BitVec 5) : Reg := Reg.ofNum field.toNat

/-- The register with a five-bit field where the form reads 31 as `xzr`, which no `Reg` is. -/
def Reg.ofGp (field : BitVec 5) : Option Reg :=
  if field.toNat = 31 then none else some (Reg.ofNum field.toNat)

/-- The five-bit field at bit `pos` of a word. -/
def field5 (word : BitVec 32) (pos : Nat) : BitVec 5 := word.extractLsb' pos 5

/-- The `rd` field. -/
def rdOf (word : BitVec 32) : BitVec 5 := field5 word 0
/-- The `rn` field. -/
def rnOf (word : BitVec 32) : BitVec 5 := field5 word 5
/-- The `ra` field. -/
def raOf (word : BitVec 32) : BitVec 5 := field5 word 10
/-- The `rm` field. -/
def rmOf (word : BitVec 32) : BitVec 5 := field5 word 16
/-- The 12-bit immediate at bit 10. -/
def imm12Of (word : BitVec 32) : BitVec 12 := word.extractLsb' 10 12
/-- The 16-bit immediate at bit 5. -/
def imm16Of (word : BitVec 32) : BitVec 16 := word.extractLsb' 5 16
/-- The 2-bit shift at bit 21. -/
def hwOf (word : BitVec 32) : BitVec 2 := word.extractLsb' 21 2
/-- The condition at bit 12. -/
def csetCondOf (word : BitVec 32) : BitVec 4 := word.extractLsb' 12 4
/-- The 26-bit word offset at bit 0. -/
def imm26Of (word : BitVec 32) : BitVec 26 := word.extractLsb' 0 26
/-- The condition at bit 0. -/
def bcondCondOf (word : BitVec 32) : BitVec 4 := word.extractLsb' 0 4
/-- The 19-bit word offset at bit 5. -/
def imm19Of (word : BitVec 32) : BitVec 19 := word.extractLsb' 5 19

/-- The condition that a `cset` word tests, whose field holds the inverted condition. -/
def csetCond (field : BitVec 4) : Option Cond :=
  (Cond.ofCode field.toNat).map Cond.invert

/-- A plain register operation from the three register fields of a word. -/
def readReg (op : RegOp) (word : BitVec 32) : Option MachInstr := do
  pure (.plain (.reg op (← Reg.ofGp (rdOf word)) (← Reg.ofGp (rnOf word)) (← Reg.ofGp (rmOf word))))

/-- The instruction a word of a form holds, read from its fields, or `none` when a field holds
a value the subset does not have. -/
def Form.read (form : Form) (word : BitVec 32) : Option MachInstr :=
  match form with
  | .add => readReg .add word
  | .sub => readReg .sub word
  | .and => readReg .and word
  | .orr => readReg .orr word
  | .eor => readReg .eor word
  | .mul => readReg .mul word
  | .udiv => readReg .udiv word
  | .lslv => readReg .lslv word
  | .lsrv => readReg .lsrv word
  | .mvn => do pure (.plain (.mvn (← Reg.ofGp (rdOf word)) (← Reg.ofGp (rmOf word))))
  | .msub => do
    pure (.plain (.msub (← Reg.ofGp (rdOf word)) (← Reg.ofGp (rnOf word))
      (← Reg.ofGp (rmOf word)) (← Reg.ofGp (raOf word))))
  | .addImm => some (.plain (.addImm (Reg.ofSp (rdOf word)) (Reg.ofSp (rnOf word))
      (imm12Of word).toNat))
  | .subImm => some (.plain (.subImm (Reg.ofSp (rdOf word)) (Reg.ofSp (rnOf word))
      (imm12Of word).toNat))
  | .cmp => do pure (.plain (.cmp (← Reg.ofGp (rnOf word)) (← Reg.ofGp (rmOf word))))
  | .cmpImm => some (.plain (.cmpImm (Reg.ofSp (rnOf word)) (imm12Of word).toNat))
  | .movz => do
    pure (.plain (.movz (← Reg.ofGp (rdOf word)) (imm16Of word).toNat (hwOf word).toNat))
  | .movk => do
    pure (.plain (.movk (← Reg.ofGp (rdOf word)) (imm16Of word).toNat (hwOf word).toNat))
  | .cset => do pure (.plain (.cset (← Reg.ofGp (rdOf word)) (← csetCond (csetCondOf word))))
  | .ldr1 => readLoad .w1 word
  | .ldr2 => readLoad .w2 word
  | .ldr4 => readLoad .w4 word
  | .ldr8 => readLoad .w8 word
  | .str1 => readStore .w1 word
  | .str2 => readStore .w2 word
  | .str4 => readStore .w4 word
  | .str8 => readStore .w8 word
  | .b => some (.bRel (4 * (imm26Of word).toInt))
  | .bcond => do pure (.bcondRel (← Cond.ofCode (bcondCondOf word).toNat) (4 * (imm19Of word).toInt))
  | .bl => some (.blRel (4 * (imm26Of word).toInt))
  | .ret => some (.plain .ret)
  | .svc => some (.plain .svc)
where
  /-- A load of a width from the fields of a word. -/
  readLoad (width : Flat.Width) (word : BitVec 32) : Option MachInstr := do
    pure (.plain (.ldr width (← Reg.ofGp (rdOf word)) (Reg.ofSp (rnOf word))
      ((imm12Of word).toNat * width.bytes)))
  /-- A store of a width from the fields of a word. -/
  readStore (width : Flat.Width) (word : BitVec 32) : Option MachInstr := do
    pure (.plain (.str width (← Reg.ofGp (rdOf word)) (Reg.ofSp (rnOf word))
      ((imm12Of word).toNat * width.bytes)))

/-- Whether a word holds a form's pattern in the bits the form fixes. -/
def Form.matches (form : Form) (word : BitVec 32) : Bool :=
  word &&& form.mask == form.pattern

/-- Decode one word: the instruction of the form it matches, if any. -/
def decodeWord (word : BitVec 32) : Option MachInstr :=
  (Form.all.find? (·.matches word)).bind (·.read word)

/-- The word of the first four bytes, little-endian. -/
def readWord : List UInt8 → Option (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: _ =>
    some (BitVec.ofNat 32 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat))
  | _ => none

/-- Decode the instruction at the front of `bytes`. -/
def decode (bytes : List UInt8) : Option MachInstr :=
  (readWord bytes).bind decodeWord

end Millipede.A64
