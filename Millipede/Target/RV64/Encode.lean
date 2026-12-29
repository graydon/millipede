module

public import Millipede.Target.RV64.Instr
public import Millipede.Target.RV.Encode

/-!
# The RISC-V 64 encoder

Every instruction of the subset is one 32-bit word, little-endian in memory, with a 6-bit shift
amount and 1-, 2-, 4-, and 8-byte loads and stores.
-/

namespace Millipede.RV64

public abbrev MachInstr :=
  RV.MachInstr Flat.Width

public abbrev Shape :=
  RV.Shape

public abbrev Form :=
  RV.Form Flat.Width

/-- The bits of a shape's fields on RV64. -/
@[expose]
public def Shape.fields : Shape → BitVec 32 :=
  RV.Shape.fieldsWith true

/-- `loadPattern` returns the RV64 opcode and `funct3` bits for `lbu`, `lhu`, `lwu`, and `ld`. -/
@[expose]
public def loadPattern : Flat.Width → BitVec 32
  | .w1 => 0x00004003
  | .w2 => 0x00005003
  | .w4 => 0x00006003
  | .w8 => 0x00003003

/-- `storePattern` returns the RV64 opcode and `funct3` bits for `sb`, `sh`, `sw`, and `sd`. -/
@[expose]
public def storePattern : Flat.Width → BitVec 32
  | .w1 => 0x00000023
  | .w2 => 0x00001023
  | .w4 => 0x00002023
  | .w8 => 0x00003023

public abbrev Form.shape (form : Form) : Shape :=
  RV.Form.shape form

/-- `Form.pattern` returns the fixed opcode, `funct3`, and `funct7` bits of a form. -/
@[expose]
public def Form.pattern : Form → BitVec 32 :=
  RV.Form.patternWith loadPattern storePattern

/-- The word of a machine instruction, if any; a jump or branch holds its offset in halfwords. -/
@[expose]
public def encode : MachInstr → Option (BitVec 32) :=
  RV.encodeWith true loadPattern storePattern

/-- The bytes of a machine instruction, or `none` when it has no word. -/
@[expose]
public def encodeBytes : MachInstr → Option (List UInt8) :=
  RV.encodeBytesWith true loadPattern storePattern

end Millipede.RV64
