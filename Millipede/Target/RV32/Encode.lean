module

public import Millipede.Target.RV32.Instr
public import Millipede.Target.RV.Encode

/-!
# The RISC-V 32 encoder

Every instruction of the subset is one 32-bit word, little-endian in memory, with a 5-bit shift
amount and 1-, 2-, and 4-byte loads and stores.
-/

namespace Millipede.RV32

public abbrev MachInstr :=
  RV.MachInstr MemWidth

public abbrev Shape :=
  RV.Shape

public abbrev Form :=
  RV.Form MemWidth

/-- The bits of a shape's fields on RV32. -/
@[expose]
public def Shape.fields : Shape → BitVec 32 :=
  RV.Shape.fieldsWith false

/-- `loadPattern` returns the RV32 opcode and `funct3` bits for `lbu`, `lhu`, and `lw`. -/
@[expose]
public def loadPattern : MemWidth → BitVec 32
  | .w1 => 0x00004003
  | .w2 => 0x00005003
  | .w4 => 0x00002003

/-- `storePattern` returns the RV32 opcode and `funct3` bits for `sb`, `sh`, and `sw`. -/
@[expose]
public def storePattern : MemWidth → BitVec 32
  | .w1 => 0x00000023
  | .w2 => 0x00001023
  | .w4 => 0x00002023

public abbrev Form.shape (form : Form) : Shape :=
  RV.Form.shape form

/-- `Form.pattern` returns the fixed opcode, `funct3`, and `funct7` bits of a form. -/
@[expose]
public def Form.pattern : Form → BitVec 32 :=
  RV.Form.patternWith loadPattern storePattern

/-- The word of a machine instruction, if any; a jump or branch holds its offset in halfwords. -/
@[expose]
public def encode : MachInstr → Option (BitVec 32) :=
  RV.encodeWith false loadPattern storePattern

/-- The bytes of a machine instruction, or `none` when it has no word. -/
@[expose]
public def encodeBytes : MachInstr → Option (List UInt8) :=
  RV.encodeBytesWith false loadPattern storePattern

end Millipede.RV32
