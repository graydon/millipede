module

public import Millipede.Target.A64.Instr

/-!
# The AArch64 encoder

Every AArch64 instruction is one 32-bit word, little-endian in memory. The encoder gives the word
of one machine instruction, `MachInstr`, which is an `Instr` whose branches and calls carry a
byte offset from the instruction's own address in place of a label or a symbol. The assembler in
`Millipede.Target.A64.Asm` resolves labels into such offsets, and the decoder in
`Millipede.Target.A64.Decode` is proved inverse to the encoder in
`Millipede.Target.A64.RoundTrip`.

Each instruction of the subset has one form: a fixed pattern of bits and a shape, which says
where the form's fields lie, such as the three register fields of `add` or the immediate of
`movz`. The word of an instruction is the pattern with the fields placed in it. `encode` is
partial: it refuses a label, a symbolic branch or call, `sp` where the form reads register 31
as `xzr`, and an immediate or offset that its field cannot hold, so every instruction it accepts
has exactly one word and the decoder recovers it.
-/

@[expose] public section

namespace Millipede.A64

/-- A machine instruction: a plain instruction, or a branch or call whose target is given as a
byte offset from the address of the instruction. A `plain` instruction is never a label, a
branch or a call. -/
inductive MachInstr where
  /-- an instruction other than a label, branch or call -/
  | plain (instr : Instr)
  /-- `b` to the instruction's own address plus `offset` -/
  | bRel (offset : Int)
  /-- `b.cond` to the instruction's own address plus `offset` -/
  | bcondRel (cond : Cond) (offset : Int)
  /-- `bl` to the instruction's own address plus `offset` -/
  | blRel (offset : Int)
  deriving DecidableEq, Repr, Inhabited

/-! ## Shapes and forms -/

/-- Where a form's fields lie in its word. Register fields are five bits: `rd` at bit 0, `rn` at
bit 5, `ra` at bit 10 and `rm` at bit 16. -/
inductive Shape where
  /-- `rd`, `rn` and `rm` -/
  | r3
  /-- `rd`, `rn`, `ra` and `rm` -/
  | r4
  /-- `rd` and `rm` -/
  | rdm
  /-- `rn` and `rm` -/
  | rnm
  /-- `rd`, `rn` and a 12-bit immediate at bit 10 -/
  | i12
  /-- `rn` and a 12-bit immediate at bit 10 -/
  | ni12
  /-- `rd`, a 16-bit immediate at bit 5 and a 2-bit shift at bit 21 -/
  | wide
  /-- `rd` and a condition at bit 12 -/
  | cset
  /-- a 26-bit word offset at bit 0 -/
  | b26
  /-- a condition at bit 0 and a 19-bit word offset at bit 5 -/
  | bcond
  /-- no field -/
  | fixed
  deriving DecidableEq, Repr

/-- The bits of a shape's fields. -/
def Shape.fields : Shape → BitVec 32
  | .r3 => 0x001F03FF
  | .r4 => 0x001F7FFF
  | .rdm => 0x001F001F
  | .rnm => 0x001F03E0
  | .i12 => 0x003FFFFF
  | .ni12 => 0x003FFFE0
  | .wide => 0x007FFFFF
  | .cset => 0x0000F01F
  | .b26 => 0x03FFFFFF
  | .bcond => 0x00FFFFEF
  | .fixed => 0

/-- The bits a form fixes, every bit outside its fields. -/
def Shape.mask (shape : Shape) : BitVec 32 := ~~~shape.fields

/-- A form of the subset: one instruction, or one width of a load or store. -/
inductive Form where
  | add | sub | and | orr | eor | mul | udiv | lslv | lsrv
  | mvn | msub | addImm | subImm | cmp | cmpImm | movz | movk | cset
  | ldr1 | ldr2 | ldr4 | ldr8 | str1 | str2 | str4 | str8
  | b | bcond | bl | ret | svc
  deriving DecidableEq, Repr

/-- Every form, in the order the decoder tries them. -/
def Form.all : List Form :=
  [.add, .sub, .and, .orr, .eor, .mul, .udiv, .lslv, .lsrv, .mvn, .msub, .addImm, .subImm, .cmp,
   .cmpImm, .movz, .movk, .cset, .ldr1, .ldr2, .ldr4, .ldr8, .str1, .str2, .str4, .str8, .b,
   .bcond, .bl, .ret, .svc]

/-- The shape of a form. -/
def Form.shape : Form → Shape
  | .add | .sub | .and | .orr | .eor | .mul | .udiv | .lslv | .lsrv => .r3
  | .mvn => .rdm
  | .msub => .r4
  | .addImm | .subImm | .ldr1 | .ldr2 | .ldr4 | .ldr8 | .str1 | .str2 | .str4 | .str8 => .i12
  | .cmp => .rnm
  | .cmpImm => .ni12
  | .movz | .movk => .wide
  | .cset => .cset
  | .b | .bl => .b26
  | .bcond => .bcond
  | .ret | .svc => .fixed

/-- The bits a form fixes, as its word holds them. A register that the form fixes, such as the
`xzr` of `cmp`, is part of the pattern. -/
def Form.pattern : Form → BitVec 32
  | .add => 0x8B000000 | .sub => 0xCB000000 | .and => 0x8A000000 | .orr => 0xAA000000
  | .eor => 0xCA000000 | .mul => 0x9B007C00 | .udiv => 0x9AC00800 | .lslv => 0x9AC02000
  | .lsrv => 0x9AC02400 | .mvn => 0xAA2003E0 | .msub => 0x9B008000 | .addImm => 0x91000000
  | .subImm => 0xD1000000 | .cmp => 0xEB00001F | .cmpImm => 0xF100001F | .movz => 0xD2800000
  | .movk => 0xF2800000 | .cset => 0x9A9F07E0
  | .ldr1 => 0x39400000 | .ldr2 => 0x79400000 | .ldr4 => 0xB9400000 | .ldr8 => 0xF9400000
  | .str1 => 0x39000000 | .str2 => 0x79000000 | .str4 => 0xB9000000 | .str8 => 0xF9000000
  | .b => 0x14000000 | .bcond => 0x54000000 | .bl => 0x94000000 | .ret => 0xD65F03C0
  | .svc => 0xD4000001

/-- The bits a form fixes. -/
def Form.mask (form : Form) : BitVec 32 := form.shape.mask

/-- The form of a register operation. -/
def RegOp.form : RegOp → Form
  | .add => .add | .sub => .sub | .and => .and | .orr => .orr | .eor => .eor | .mul => .mul
  | .udiv => .udiv | .lslv => .lslv | .lsrv => .lsrv

/-- The form of a load of a width. -/
def ldrForm : Flat.Width → Form
  | .w1 => .ldr1 | .w2 => .ldr2 | .w4 => .ldr4 | .w8 => .ldr8

/-- The form of a store of a width. -/
def strForm : Flat.Width → Form
  | .w1 => .str1 | .w2 => .str2 | .w4 => .str4 | .w8 => .str8

/-! ## Fields -/

/-- A register's five-bit field. -/
def Reg.bits (reg : Reg) : BitVec 5 := BitVec.ofNat 5 reg.num

/-- A register's field where the form reads 31 as `xzr`, which `sp` cannot take. -/
def Reg.gp (reg : Reg) : Option (BitVec 5) := if reg = .sp then none else some reg.bits

/-- A five-bit field placed at bit `pos` of a word. -/
def at5 (field : BitVec 5) (pos : Nat) : BitVec 32 := field.setWidth 32 <<< pos

/-- The word of shape `r3`. -/
def packR3 (pattern : BitVec 32) (rd rn rm : BitVec 5) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| at5 rn 5 ||| at5 rm 16

/-- The word of shape `r4`. -/
def packR4 (pattern : BitVec 32) (rd rn rm ra : BitVec 5) : BitVec 32 :=
  packR3 pattern rd rn rm ||| at5 ra 10

/-- The word of shape `rdm`. -/
def packRdm (pattern : BitVec 32) (rd rm : BitVec 5) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| at5 rm 16

/-- The word of shape `rnm`. -/
def packRnm (pattern : BitVec 32) (rn rm : BitVec 5) : BitVec 32 :=
  pattern ||| at5 rn 5 ||| at5 rm 16

/-- The word of shape `i12`. -/
def packI12 (pattern : BitVec 32) (rd rn : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| at5 rn 5 ||| imm.setWidth 32 <<< 10

/-- The word of shape `ni12`. -/
def packNI12 (pattern : BitVec 32) (rn : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| at5 rn 5 ||| imm.setWidth 32 <<< 10

/-- The word of shape `wide`. -/
def packWide (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 16) (hw : BitVec 2) :
    BitVec 32 :=
  pattern ||| at5 rd 0 ||| imm.setWidth 32 <<< 5 ||| hw.setWidth 32 <<< 21

/-- The word of shape `cset`. -/
def packCset (pattern : BitVec 32) (rd : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| cond.setWidth 32 <<< 12

/-- The word of shape `b26`. -/
def packB26 (pattern : BitVec 32) (imm : BitVec 26) : BitVec 32 :=
  pattern ||| imm.setWidth 32

/-- The word of shape `bcond`. -/
def packBcond (pattern : BitVec 32) (cond : BitVec 4) (imm : BitVec 19) : BitVec 32 :=
  pattern ||| cond.setWidth 32 ||| imm.setWidth 32 <<< 5

/-- An unsigned immediate that fits `bits` bits, as a field. -/
def immField (bits value : Nat) : Option (BitVec bits) :=
  if value < 2 ^ bits then some (BitVec.ofNat bits value) else none

/-- The word offset of a branch `offset` bytes away, as a signed field of `bits` bits, when the
offset is a multiple of four in reach. -/
def branchField (bits : Nat) (offset : Int) : Option (BitVec bits) :=
  if offset % 4 = 0 ∧ -(2 ^ (bits + 1) : Int) ≤ offset ∧ offset < 2 ^ (bits + 1) then
    some (BitVec.ofInt bits (offset / 4))
  else none

/-- The scaled offset field of a load or store of `width` bytes, when the offset is a multiple of
the width in reach. -/
def offsetField (width : Flat.Width) (offset : Nat) : Option (BitVec 12) :=
  if offset % width.bytes = 0 then immField 12 (offset / width.bytes) else none

/-! ## Words -/

/-- The word of a plain instruction, or `none` for a label, branch or call, `sp` in a position
that reads 31 as `xzr`, or an operand out of range. -/
def encodeInstr : Instr → Option (BitVec 32)
  | .reg op dst lhs rhs => do pure (packR3 op.form.pattern (← dst.gp) (← lhs.gp) (← rhs.gp))
  | .mvn dst src => do pure (packRdm Form.mvn.pattern (← dst.gp) (← src.gp))
  | .msub dst lhs rhs acc => do
    pure (packR4 Form.msub.pattern (← dst.gp) (← lhs.gp) (← rhs.gp) (← acc.gp))
  | .addImm dst src imm => do pure (packI12 Form.addImm.pattern dst.bits src.bits (← immField 12 imm))
  | .subImm dst src imm => do pure (packI12 Form.subImm.pattern dst.bits src.bits (← immField 12 imm))
  | .cmp lhs rhs => do pure (packRnm Form.cmp.pattern (← lhs.gp) (← rhs.gp))
  | .cmpImm lhs imm => do pure (packNI12 Form.cmpImm.pattern lhs.bits (← immField 12 imm))
  | .movz dst imm shift => do
    pure (packWide Form.movz.pattern (← dst.gp) (← immField 16 imm) (← immField 2 shift))
  | .movk dst imm shift => do
    pure (packWide Form.movk.pattern (← dst.gp) (← immField 16 imm) (← immField 2 shift))
  | .cset dst cond => do
    pure (packCset Form.cset.pattern (← dst.gp) (BitVec.ofNat 4 cond.invert.code))
  | .ldr width dst base offset => do
    pure (packI12 (ldrForm width).pattern (← dst.gp) base.bits (← offsetField width offset))
  | .str width src base offset => do
    pure (packI12 (strForm width).pattern (← src.gp) base.bits (← offsetField width offset))
  | .label _ => none
  | .b _ => none
  | .bcond _ _ => none
  | .bl _ => none
  | .ret => some Form.ret.pattern
  | .svc => some Form.svc.pattern

/-- The word of a machine instruction, or `none` when it has none. A branch's field holds its
offset in words from the instruction. -/
def encode : MachInstr → Option (BitVec 32)
  | .plain instr => encodeInstr instr
  | .bRel offset => (branchField 26 offset).map (packB26 Form.b.pattern)
  | .bcondRel cond offset =>
    (branchField 19 offset).map (packBcond Form.bcond.pattern (BitVec.ofNat 4 cond.code))
  | .blRel offset => (branchField 26 offset).map (packB26 Form.bl.pattern)

/-- The length of every instruction, in bytes. -/
def instrLength : Nat := 4

/-- The four little-endian bytes of a word. -/
def wordBytes (word : BitVec 32) : List UInt8 :=
  [UInt8.ofNat word.toNat, UInt8.ofNat (word.toNat / 2 ^ 8), UInt8.ofNat (word.toNat / 2 ^ 16),
   UInt8.ofNat (word.toNat / 2 ^ 24)]

/-- The bytes of a machine instruction, or `none` when it has no word. -/
def encodeBytes (instr : MachInstr) : Option (List UInt8) :=
  (encode instr).map wordBytes

end Millipede.A64
