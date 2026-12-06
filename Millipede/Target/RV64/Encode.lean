module

public import Millipede.Target.RV64.Instr
public import Millipede.Backend.Encoding

/-!
# The RISC-V 64 encoder

Every instruction of the subset is one 32-bit word, little-endian in memory. The encoder gives the
word of one machine instruction, `MachInstr`, which is an `Instr` whose branches and calls carry
a byte offset from the instruction's own address in place of a label or a symbol. The assembler
in `Millipede.Target.RV64.Asm` resolves labels into such offsets, and the decoder in
`Millipede.Target.RV64.Decode` is proved inverse to the encoder in
`Millipede.Target.RV64.RoundTrip`.

Each instruction of the subset has one form: a fixed pattern of bits and a shape, which is one of
the base formats of RISC-V, R, I, S, B, U and J, or the I format of a shift by six bits. The word
of an instruction is the pattern with the fields placed in it, and the S, B and J formats
scatter their immediates over several fields as the specification lays them out. `encode` is
partial: it refuses a label, a symbolic branch or call, and an immediate or offset that its field
cannot hold, so every instruction it accepts has exactly one word and the decoder recovers it.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (immField simmField wordBytes)

/-- A machine instruction: a plain instruction, or a jump or branch whose target is given as a
byte offset from the address of the instruction. A `plain` instruction is never a label, a jump,
a branch or a call. -/
inductive MachInstr where
  /-- an instruction other than a label, jump, branch or call -/
  | plain (instr : Instr)
  /-- `jal rd` to the instruction's own address plus `offset` -/
  | jalRel (rd : Reg) (offset : Int)
  /-- a conditional branch to the instruction's own address plus `offset` -/
  | branchRel (cond : Cond) (lhs rhs : Reg) (offset : Int)
  deriving DecidableEq, Repr, Inhabited

/-! ## Shapes and forms -/

/-- Where a form's fields lie in its word. Register fields are five bits: `rd` at bit 7, `rs1` at
bit 15 and `rs2` at bit 20. -/
inductive Shape where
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
def Shape.fields : Shape → BitVec 32
  | .r => 0x01FF8F80
  | .i => 0xFFFF8F80
  | .shift => 0x03FF8F80
  | .s => 0xFFFF8F80
  | .b => 0xFFFF8F80
  | .u => 0xFFFFFF80
  | .j => 0xFFFFFF80
  | .fixed => 0

/-- The bits a form fixes, every bit outside its fields. -/
def Shape.mask (shape : Shape) : BitVec 32 := ~~~shape.fields

/-- A form of the subset: one instruction, or one width of a load or store. -/
inductive Form where
  | add | sub | and | or | xor | sll | srl | sltu | mul | divu | remu
  | addi | xori | sltiu | slli | lui
  | lbu | lhu | lwu | ld | sb | sh | sw | sd
  | beq | bne | bltu | bgeu | jal | ret | ecall
  deriving DecidableEq, Repr

/-- Every form, in the order the decoder tries them. -/
def Form.all : List Form :=
  [.add, .sub, .and, .or, .xor, .sll, .srl, .sltu, .mul, .divu, .remu, .addi, .xori, .sltiu,
   .slli, .lui, .lbu, .lhu, .lwu, .ld, .sb, .sh, .sw, .sd, .beq, .bne, .bltu, .bgeu, .jal, .ret,
   .ecall]

/-- The shape of a form. -/
def Form.shape : Form → Shape
  | .add | .sub | .and | .or | .xor | .sll | .srl | .sltu | .mul | .divu | .remu => .r
  | .addi | .xori | .sltiu | .lbu | .lhu | .lwu | .ld => .i
  | .slli => .shift
  | .lui => .u
  | .sb | .sh | .sw | .sd => .s
  | .beq | .bne | .bltu | .bgeu => .b
  | .jal => .j
  | .ret | .ecall => .fixed

/-- The bits a form fixes, as its word holds them: the opcode, `funct3` and `funct7`. -/
def Form.pattern : Form → BitVec 32
  | .add => 0x00000033 | .sub => 0x40000033 | .sll => 0x00001033 | .sltu => 0x00003033
  | .xor => 0x00004033 | .srl => 0x00005033 | .or => 0x00006033 | .and => 0x00007033
  | .mul => 0x02000033 | .divu => 0x02005033 | .remu => 0x02007033
  | .addi => 0x00000013 | .sltiu => 0x00003013 | .xori => 0x00004013 | .slli => 0x00001013
  | .lui => 0x00000037
  | .lbu => 0x00004003 | .lhu => 0x00005003 | .lwu => 0x00006003 | .ld => 0x00003003
  | .sb => 0x00000023 | .sh => 0x00001023 | .sw => 0x00002023 | .sd => 0x00003023
  | .beq => 0x00000063 | .bne => 0x00001063 | .bltu => 0x00006063 | .bgeu => 0x00007063
  | .jal => 0x0000006F | .ret => 0x00008067 | .ecall => 0x00000073

/-- The bits a form fixes. -/
def Form.mask (form : Form) : BitVec 32 := form.shape.mask

/-- The form of a register operation. -/
def RegOp.form : RegOp → Form
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor | .sll => .sll
  | .srl => .srl | .sltu => .sltu | .mul => .mul | .divu => .divu | .remu => .remu

/-- The form of an immediate operation. -/
def ImmOp.form : ImmOp → Form
  | .addi => .addi | .xori => .xori | .sltiu => .sltiu

/-- The form of a load of a width. -/
def loadForm : Flat.Width → Form
  | .w1 => .lbu | .w2 => .lhu | .w4 => .lwu | .w8 => .ld

/-- The form of a store of a width. -/
def storeForm : Flat.Width → Form
  | .w1 => .sb | .w2 => .sh | .w4 => .sw | .w8 => .sd

/-- The form of a branch condition. -/
def Cond.form : Cond → Form
  | .eq => .beq | .ne => .bne | .ltu => .bltu | .geu => .bgeu

/-! ## Fields -/

/-- A register's five-bit field. -/
def Reg.bits (reg : Reg) : BitVec 5 := BitVec.ofNat 5 reg.num

/-- A field placed at bit `pos` of a word. -/
def place {n : Nat} (field : BitVec n) (pos : Nat) : BitVec 32 := field.setWidth 32 <<< pos

/-- The word of shape R. -/
def packR (pattern : BitVec 32) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place rs2 20

/-- The word of shape I. -/
def packI (pattern : BitVec 32) (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place imm 20

/-- The word of a shift. -/
def packShift (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 6) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place shamt 20

/-- The word of shape S: the immediate's bits 4 to 0 at bit 7 and 11 to 5 at bit 25. -/
def packS (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rs1 15 ||| place rs2 20 ||| place (imm.extractLsb' 0 5) 7 |||
    place (imm.extractLsb' 5 7) 25

/-- The word of shape B, whose field holds bits 12 to 1 of the offset: offset bit 11 at bit 7,
bits 4 to 1 at bit 8, bits 10 to 5 at bit 25 and bit 12 at bit 31. -/
def packB (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rs1 15 ||| place rs2 20 ||| place (imm.extractLsb' 10 1) 7 |||
    place (imm.extractLsb' 0 4) 8 ||| place (imm.extractLsb' 4 6) 25 |||
    place (imm.extractLsb' 11 1) 31

/-- The word of shape U. -/
def packU (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 :=
  pattern ||| place rd 7 ||| place imm 12

/-- The word of shape J, whose field holds bits 20 to 1 of the offset: bits 19 to 12 at bit 12,
bit 11 at bit 20, bits 10 to 1 at bit 21 and bit 20 at bit 31. -/
def packJ (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 :=
  pattern ||| place rd 7 ||| place (imm.extractLsb' 11 8) 12 ||| place (imm.extractLsb' 10 1) 20 |||
    place (imm.extractLsb' 0 10) 21 ||| place (imm.extractLsb' 19 1) 31

/-- The field of an even offset, in halfwords, as a signed field of `bits + 1` bits, when it is in
reach. -/
def evenField (bits : Nat) (offset : Int) : Option (BitVec (bits + 1)) :=
  if offset % 2 = 0 then simmField bits (offset / 2) else none

/-! ## Words -/

/-- The word of a plain instruction, or `none` for a label, jump, branch or call, or an operand
out of range. -/
def encodeInstr : Instr → Option (BitVec 32)
  | .reg op dst lhs rhs => some (packR op.form.pattern dst.bits lhs.bits rhs.bits)
  | .imm op dst src imm => do pure (packI op.form.pattern dst.bits src.bits (← simmField 11 imm))
  | .slli dst src shamt => do
    pure (packShift Form.slli.pattern dst.bits src.bits (← immField 6 shamt))
  | .lui dst imm => do pure (packU Form.lui.pattern dst.bits (← simmField 19 imm))
  | .load width dst base offset => do
    pure (packI (loadForm width).pattern dst.bits base.bits (← simmField 11 offset))
  | .store width src base offset => do
    pure (packS (storeForm width).pattern base.bits src.bits (← simmField 11 offset))
  | .label _ => none
  | .j _ => none
  | .branch _ _ _ _ => none
  | .call _ => none
  | .ret => some Form.ret.pattern
  | .ecall => some Form.ecall.pattern

/-- The word of a machine instruction, or `none` when it has none. A jump's or branch's field
holds its offset in halfwords from the instruction. -/
def encode : MachInstr → Option (BitVec 32)
  | .plain instr => encodeInstr instr
  | .jalRel rd offset => (evenField 19 offset).map (packJ Form.jal.pattern rd.bits)
  | .branchRel cond lhs rhs offset =>
    (evenField 11 offset).map (packB cond.form.pattern lhs.bits rhs.bits)

/-- The length of every instruction, in bytes. -/
def instrLength : Nat := 4

/-- The bytes of a machine instruction, or `none` when it has no word. -/
def encodeBytes (instr : MachInstr) : Option (List UInt8) :=
  (encode instr).map wordBytes

end Millipede.RV64
