module

public import Millipede.Target.RV64.Instr
public import Millipede.Backend.Encoding

/-!
# The RISC-V 64 encoder

Every instruction of the subset is one 32-bit word, little-endian in memory. The encoder gives the
word of one machine instruction, `MachInstr`, whose branches and calls carry a byte offset in
place of a label or symbol: the pattern of its form with the fields placed as its shape says, one
of the formats R, I, S, B, U and J or the I format of a six-bit shift. `encode` refuses a label,
a symbolic branch or call, and a number its field cannot hold.
-/

namespace Millipede.RV64

open Millipede.Backend (immField simmField scaledField wordBytes)

/-- A machine instruction: plain, never a label, jump, branch or call, or a jump or branch. -/
public inductive MachInstr where
  /-- an instruction other than a label, jump, branch or call -/
  | plain (instr : Instr)
  /-- `jal rd` to the instruction's own address plus `offset` -/
  | jalRel (rd : Reg) (offset : Int)
  /-- a conditional branch to the instruction's own address plus `offset` -/
  | branchRel (cond : Cond) (lhs rhs : Reg) (offset : Int)
  deriving DecidableEq, Repr, Inhabited

/-! ## Shapes and forms -/

/-- Where a form's fields lie: five-bit `rd` at bit 7, `rs1` at bit 15 and `rs2` at bit 20. -/
public inductive Shape where
  /-- R: `rd`, `rs1` and `rs2` -/
  | r
  /-- I: `rd`, `rs1` and a 12-bit immediate at bit 20 -/
  | i
  /-- the I format of a 64-bit shift: `rd`, `rs1` and a 6-bit amount at bit 20 -/
  | shift
  /-- S: `rs1`, `rs2` and a 12-bit immediate in bits 7 to 11 and 25 to 31 -/
  | s
  /-- B: `rs1`, `rs2` and a 12-bit offset in halfwords in bits 7 to 11 and 25 to 31 -/
  | b
  /-- U: `rd` and a 20-bit immediate at bit 12 -/
  | u
  /-- J: `rd` and a 20-bit offset in halfwords in bits 12 to 31 -/
  | j
  /-- no field -/
  | fixed
  deriving DecidableEq, Repr

/-- The bits of a shape's fields. -/
@[expose] public def Shape.fields : Shape → BitVec 32
  | .r => 0x01FF8F80
  | .i => 0xFFFF8F80
  | .shift => 0x03FF8F80
  | .s => 0xFFFF8F80
  | .b => 0xFFFF8F80
  | .u => 0xFFFFFF80
  | .j => 0xFFFFFF80
  | .fixed => 0

/-- The bits a form fixes, every bit outside its fields. -/
@[expose] public def Shape.mask (shape : Shape) : BitVec 32 :=
  ~~~shape.fields

/-- A form: one instruction, with its operation, width or condition where several share a shape. -/
public inductive Form where
  | reg (op : RegOp)
  | imm (op : ImmOp)
  | slli
  | lui
  | load (width : Flat.Width)
  | store (width : Flat.Width)
  | branch (cond : Cond)
  | jal
  | ret
  | ecall
  deriving DecidableEq, Repr

/-- Every form, in the order the decoder tries them. -/
@[expose] public def Form.all : List Form :=
  [.reg .add, .reg .sub, .reg .and, .reg .or, .reg .xor, .reg .sll, .reg .srl, .reg .sltu,
    .reg .mul, .reg .mulhu, .reg .divu, .reg .remu, .reg .sra, .reg .slt, .reg .div, .reg .rem,
    .imm .addi, .imm .xori, .imm .sltiu, .slli, .lui, .load .w1, .load .w2, .load .w4, .load .w8,
    .store .w1, .store .w2, .store .w4, .store .w8, .branch .eq, .branch .ne, .branch .ltu,
    .branch .geu, .jal, .ret, .ecall]

/-- The shape of a form. -/
@[expose] public def Form.shape : Form → Shape
  | .reg _ => .r
  | .imm _ | .load _ => .i
  | .slli => .shift
  | .lui => .u
  | .store _ => .s
  | .branch _ => .b
  | .jal => .j
  | .ret | .ecall => .fixed

/-- The bits a form fixes, as its word holds them: the opcode, `funct3` and `funct7`. -/
@[expose] public def Form.pattern : Form → BitVec 32
  | .reg .add => 0x00000033
  | .reg .sub => 0x40000033
  | .reg .sll => 0x00001033
  | .reg .sltu => 0x00003033
  | .reg .xor => 0x00004033
  | .reg .srl => 0x00005033
  | .reg .or => 0x00006033
  | .reg .and => 0x00007033
  | .reg .mul => 0x02000033
  | .reg .mulhu => 0x02003033
  | .reg .divu => 0x02005033
  | .reg .remu => 0x02007033
  | .reg .sra => 0x40005033
  | .reg .slt => 0x00002033
  | .reg .div => 0x02004033
  | .reg .rem => 0x02006033
  | .imm .addi => 0x00000013
  | .imm .sltiu => 0x00003013
  | .imm .xori => 0x00004013
  | .slli => 0x00001013
  | .lui => 0x00000037
  | .load .w1 => 0x00004003
  | .load .w2 => 0x00005003
  | .load .w4 => 0x00006003
  | .load .w8 => 0x00003003
  | .store .w1 => 0x00000023
  | .store .w2 => 0x00001023
  | .store .w4 => 0x00002023
  | .store .w8 => 0x00003023
  | .branch .eq => 0x00000063
  | .branch .ne => 0x00001063
  | .branch .ltu => 0x00006063
  | .branch .geu => 0x00007063
  | .jal => 0x0000006F
  | .ret => 0x00008067
  | .ecall => 0x00000073

/-- The bits a form fixes. -/
@[expose] public def Form.mask (form : Form) : BitVec 32 :=
  form.shape.mask

/-! ## Fields -/

/-- A register's five-bit field. -/
@[expose] public def Reg.bits (reg : Reg) : BitVec 5 :=
  BitVec.ofNat 5 reg.num

/-- A field placed at bit `pos` of a word. -/
@[expose] public def place {n : Nat} (field : BitVec n) (pos : Nat) : BitVec 32 :=
  field.setWidth 32 <<< pos

/-- The word of shape R. -/
@[expose] public def packR (pattern : BitVec 32) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place rs2 20

/-- The word of shape I. -/
@[expose] public def packI (pattern : BitVec 32) (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place imm 20

/-- The word of a shift. -/
@[expose] public def packShift (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 6) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place shamt 20

/-- The word of shape S: the immediate's bits 4 to 0 at bit 7 and 11 to 5 at bit 25. -/
@[expose] public def packS (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rs1 15 ||| place rs2 20 ||| place (imm.extractLsb' 0 5) 7 |||
    place (imm.extractLsb' 5 7) 25

/-- The word of shape B, whose field holds bits 12 to 1 of the offset: offset bit 11 at bit 7,
bits 4 to 1 at bit 8, bits 10 to 5 at bit 25 and bit 12 at bit 31. -/
@[expose] public def packB (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rs1 15 ||| place rs2 20 ||| place (imm.extractLsb' 10 1) 7 |||
    place (imm.extractLsb' 0 4) 8 |||
    place (imm.extractLsb' 4 6) 25 |||
    place (imm.extractLsb' 11 1) 31

/-- The word of shape U. -/
@[expose] public def packU (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 :=
  pattern ||| place rd 7 ||| place imm 12

/-- The word of shape J, whose field holds bits 20 to 1 of the offset: bits 19 to 12 at bit 12,
bit 11 at bit 20, bits 10 to 1 at bit 21 and bit 20 at bit 31. -/
@[expose] public def packJ (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 :=
  pattern ||| place rd 7 ||| place (imm.extractLsb' 11 8) 12 ||| place (imm.extractLsb' 10 1) 20 |||
    place (imm.extractLsb' 0 10) 21 |||
    place (imm.extractLsb' 19 1) 31

/-! ## Words -/

/-- The word of a plain instruction, or `none` for a jump, call, label or operand out of range. -/
@[expose] public def encodeInstr : Instr → Option (BitVec 32)
  | .reg op dst lhs rhs => some (packR (Form.reg op).pattern dst.bits lhs.bits rhs.bits)
  | .imm op dst src imm => do
    pure (packI (Form.imm op).pattern dst.bits src.bits (← simmField 11 imm))
  | .slli dst src shamt => do
    pure (packShift Form.slli.pattern dst.bits src.bits (← immField 6 shamt))
  | .lui dst imm => do
    pure (packU Form.lui.pattern dst.bits (← simmField 19 imm))
  | .load width dst base offset => do
    pure (packI (Form.load width).pattern dst.bits base.bits (← simmField 11 offset))
  | .store width src base offset => do
    pure (packS (Form.store width).pattern base.bits src.bits (← simmField 11 offset))
  | .label _ => none
  | .j _ => none
  | .branch _ _ _ _ => none
  | .call _ => none
  | .ret => some Form.ret.pattern
  | .ecall => some Form.ecall.pattern

/-- The word of a machine instruction, if any; a jump or branch holds its offset in halfwords. -/
@[expose] public def encode : MachInstr → Option (BitVec 32)
  | .plain instr => encodeInstr instr
  | .jalRel rd offset => (scaledField 2 19 offset).map (packJ Form.jal.pattern rd.bits)
  | .branchRel cond lhs rhs offset =>
    (scaledField 2 11 offset).map (packB (Form.branch cond).pattern lhs.bits rhs.bits)

/-- The length of every instruction, in bytes. -/
@[expose] public def instrLength : Nat :=
  4

/-- The bytes of a machine instruction, or `none` when it has no word. -/
@[expose] public def encodeBytes (instr : MachInstr) : Option (List UInt8) :=
  (encode instr).map wordBytes

end Millipede.RV64
