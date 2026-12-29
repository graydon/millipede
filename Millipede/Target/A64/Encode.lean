module

public import Millipede.Target.A64.Instr
public import Millipede.Backend.Encoding

/-!
# The AArch64 encoder

Every AArch64 instruction is one 32-bit word, little-endian in memory. The encoder gives the word
of one machine instruction, `MachInstr`, whose branches and calls carry a byte offset in place of
a label or symbol: the pattern of the instruction's form with its fields placed in it, as the
form's shape says. `encode` refuses a label, a symbolic branch or call, `sp` where 31 reads as
`xzr`, and a number its field cannot hold.
-/

namespace Millipede.A64

open Millipede.Backend (immField scaledField wordBytes)

/-- A machine instruction: plain, never a label, branch or call, or a branch or call by offset. -/
public inductive MachInstr where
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
public inductive Shape where
  /-- `rd`, `rn` and `rm` -/
  | r3
  /-- `rd`, `rn`, `ra` and `rm` -/
  | r4
  /-- `rd` and `rm` -/
  | rdm
  /-- `rn` and `rm` -/
  | rnm
  /-- `rd`, `rn`, `rm` and the shift bit `S` at bit 12 -/
  | r3s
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
@[expose]
public def Shape.fields : Shape → BitVec 32
  | .r3 => 0x001F03FF
  | .r4 => 0x001F7FFF
  | .r3s => 0x001F13FF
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
@[expose]
public def Shape.mask (shape : Shape) : BitVec 32 :=
  ~~~shape.fields

/-- A form: one instruction, with its operation or width where several share a shape. -/
public inductive Form where
  | reg (op : RegOp)
  | mvn
  | msub
  | addImm
  | subImm
  | cmp
  | cmpImm
  | movz
  | movk
  | cset
  | ldr (width : Flat.Width)
  | str (width : Flat.Width)
  | ldrIdx (width : Flat.Width)
  | strIdx (width : Flat.Width)
  | b
  | bcond
  | bl
  | ret
  | svc
  deriving DecidableEq, Repr

/-- Every form, in the order the decoder tries them. -/
@[expose]
public def Form.all : List Form :=
  [.reg .add, .reg .sub, .reg .and, .reg .orr, .reg .eor, .reg .mul, .reg .umulh, .reg .udiv,
    .reg .sdiv, .reg .lslv, .reg .lsrv, .reg .asrv, .mvn, .msub, .addImm, .subImm, .cmp, .cmpImm,
    .movz, .movk, .cset, .ldr .w1, .ldr .w2, .ldr .w4, .ldr .w8, .str .w1, .str .w2, .str .w4,
    .str .w8, .ldrIdx .w1, .ldrIdx .w2, .ldrIdx .w4, .ldrIdx .w8, .strIdx .w1, .strIdx .w2,
    .strIdx .w4, .strIdx .w8, .b, .bcond, .bl, .ret, .svc]

/-- The shape of a form. -/
@[expose]
public def Form.shape : Form → Shape
  | .reg _ => .r3
  | .mvn => .rdm
  | .msub => .r4
  | .addImm | .subImm | .ldr _ | .str _ => .i12
  | .ldrIdx _ | .strIdx _ => .r3s
  | .cmp => .rnm
  | .cmpImm => .ni12
  | .movz | .movk => .wide
  | .cset => .cset
  | .b | .bl => .b26
  | .bcond => .bcond
  | .ret | .svc => .fixed

/-- The bits a form fixes, as its word holds them. A register that the form fixes, such as the
`xzr` of `cmp`, is part of the pattern. -/
@[expose]
public def Form.pattern : Form → BitVec 32
  | .reg .add => 0x8B000000
  | .reg .sub => 0xCB000000
  | .reg .and => 0x8A000000
  | .reg .orr => 0xAA000000
  | .reg .eor => 0xCA000000
  | .reg .mul => 0x9B007C00
  | .reg .umulh => 0x9BC07C00
  | .reg .udiv => 0x9AC00800
  | .reg .sdiv => 0x9AC00C00
  | .reg .lslv => 0x9AC02000
  | .reg .lsrv => 0x9AC02400
  | .reg .asrv => 0x9AC02800
  | .mvn => 0xAA2003E0
  | .msub => 0x9B008000
  | .addImm => 0x91000000
  | .subImm => 0xD1000000
  | .cmp => 0xEB00001F
  | .cmpImm => 0xF100001F
  | .movz => 0xD2800000
  | .movk => 0xF2800000
  | .cset => 0x9A9F07E0
  | .ldr .w1 => 0x39400000
  | .ldr .w2 => 0x79400000
  | .ldr .w4 => 0xB9400000
  | .ldr .w8 => 0xF9400000
  | .str .w1 => 0x39000000
  | .str .w2 => 0x79000000
  | .str .w4 => 0xB9000000
  | .str .w8 => 0xF9000000
  | .ldrIdx .w1 => 0x38606800
  | .ldrIdx .w2 => 0x78606800
  | .ldrIdx .w4 => 0xB8606800
  | .ldrIdx .w8 => 0xF8606800
  | .strIdx .w1 => 0x38206800
  | .strIdx .w2 => 0x78206800
  | .strIdx .w4 => 0xB8206800
  | .strIdx .w8 => 0xF8206800
  | .b => 0x14000000
  | .bcond => 0x54000000
  | .bl => 0x94000000
  | .ret => 0xD65F03C0
  | .svc => 0xD4000001

/-- The bits a form fixes. -/
@[expose]
public def Form.mask (form : Form) : BitVec 32 :=
  form.shape.mask

/-! ## Fields -/

/-- A register's five-bit field. -/
@[expose]
public def Reg.bits (reg : Reg) : BitVec 5 :=
  BitVec.ofNat 5 reg.num

/-- A register's field where the form reads 31 as `xzr`, which `sp` cannot take. -/
@[expose]
public def Reg.gp (reg : Reg) : Option (BitVec 5) :=
  if reg = .sp then none else some reg.bits

/-- A five-bit field placed at bit `pos` of a word. -/
@[expose]
public def at5 (field : BitVec 5) (pos : Nat) : BitVec 32 :=
  field.setWidth 32 <<< pos

/-- The word of shape `r3`. -/
@[expose]
public def packR3 (pattern : BitVec 32) (rd rn rm : BitVec 5) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| at5 rn 5 ||| at5 rm 16

/-- The word of shape `r4`. -/
@[expose]
public def packR4 (pattern : BitVec 32) (rd rn rm ra : BitVec 5) : BitVec 32 :=
  packR3 pattern rd rn rm ||| at5 ra 10

/-- The word of shape `r3s`, with `rn` read as `sp` or a register by the form. -/
@[expose]
public def packR3S (pattern : BitVec 32) (rd rn rm : BitVec 5) (s : BitVec 1) : BitVec 32 :=
  packR3 pattern rd rn rm ||| s.setWidth 32 <<< 12

/-- The word of shape `rdm`. -/
@[expose]
public def packRdm (pattern : BitVec 32) (rd rm : BitVec 5) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| at5 rm 16

/-- The word of shape `rnm`. -/
@[expose]
public def packRnm (pattern : BitVec 32) (rn rm : BitVec 5) : BitVec 32 :=
  pattern ||| at5 rn 5 ||| at5 rm 16

/-- The word of shape `i12`. -/
@[expose]
public def packI12 (pattern : BitVec 32) (rd rn : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| at5 rn 5 ||| imm.setWidth 32 <<< 10

/-- The word of shape `ni12`. -/
@[expose]
public def packNI12 (pattern : BitVec 32) (rn : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| at5 rn 5 ||| imm.setWidth 32 <<< 10

/-- The word of shape `wide`. -/
@[expose]
public def packWide (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 16) (hw : BitVec 2) :
    BitVec 32 :=
  pattern ||| at5 rd 0 ||| imm.setWidth 32 <<< 5 ||| hw.setWidth 32 <<< 21

/-- The word of shape `cset`. -/
@[expose]
public def packCset (pattern : BitVec 32) (rd : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  pattern ||| at5 rd 0 ||| cond.setWidth 32 <<< 12

/-- The word of shape `b26`. -/
@[expose]
public def packB26 (pattern : BitVec 32) (imm : BitVec 26) : BitVec 32 :=
  pattern ||| imm.setWidth 32

/-- The word of shape `bcond`. -/
@[expose]
public def packBcond (pattern : BitVec 32) (cond : BitVec 4) (imm : BitVec 19) : BitVec 32 :=
  pattern ||| cond.setWidth 32 ||| imm.setWidth 32 <<< 5

/-- The scaled offset field of a `width`-byte access, for an offset such a multiple in reach. -/
@[expose]
public def offsetField (width : Flat.Width) (offset : Nat) : Option (BitVec 12) :=
  if offset % width.bytes = 0 then immField 12 (offset / width.bytes) else none

/-! ## Words -/

/-- The word of a plain instruction, or `none` for a label, branch or call, `sp` in a position
that reads 31 as `xzr`, or an operand out of range. -/
@[expose]
public def encodeInstr : Instr → Option (BitVec 32)
  | .reg op dst lhs rhs => do
    pure (packR3 (Form.reg op).pattern (← dst.gp) (← lhs.gp) (← rhs.gp))
  | .mvn dst src => do
    pure (packRdm Form.mvn.pattern (← dst.gp) (← src.gp))
  | .msub dst lhs rhs acc => do
    pure (packR4 Form.msub.pattern (← dst.gp) (← lhs.gp) (← rhs.gp) (← acc.gp))
  | .addImm dst src imm => do
    pure (packI12 Form.addImm.pattern dst.bits src.bits (← immField 12 imm))
  | .subImm dst src imm => do
    pure (packI12 Form.subImm.pattern dst.bits src.bits (← immField 12 imm))
  | .cmp lhs rhs => do
    pure (packRnm Form.cmp.pattern (← lhs.gp) (← rhs.gp))
  | .cmpImm lhs imm => do
    pure (packNI12 Form.cmpImm.pattern lhs.bits (← immField 12 imm))
  | .movz dst imm shift => do
    pure (packWide Form.movz.pattern (← dst.gp) (← immField 16 imm) (← immField 2 shift))
  | .movk dst imm shift => do
    pure (packWide Form.movk.pattern (← dst.gp) (← immField 16 imm) (← immField 2 shift))
  | .cset dst cond => do
    pure (packCset Form.cset.pattern (← dst.gp) (BitVec.ofNat 4 cond.invert.code))
  | .ldr width dst base offset => do
    pure (packI12 (Form.ldr width).pattern (← dst.gp) base.bits (← offsetField width offset))
  | .str width src base offset => do
    pure (packI12 (Form.str width).pattern (← src.gp) base.bits (← offsetField width offset))
  | .ldrIdx width dst base index scaled => do
    pure
        (packR3S (Form.ldrIdx width).pattern (← dst.gp) base.bits (← index.gp)
          (BitVec.ofBool scaled))
  | .strIdx width src base index scaled => do
    pure
        (packR3S (Form.strIdx width).pattern (← src.gp) base.bits (← index.gp)
          (BitVec.ofBool scaled))
  | .label _ => none
  | .b _ => none
  | .bcond _ _ => none
  | .bl _ => none
  | .ret => some Form.ret.pattern
  | .svc => some Form.svc.pattern

/-- The word of a machine instruction, if any; a branch's field holds its offset in words. -/
@[expose]
public def encode : MachInstr → Option (BitVec 32)
  | .plain instr => encodeInstr instr
  | .bRel offset => (scaledField 4 25 offset).map (packB26 Form.b.pattern)
  | .bcondRel cond offset =>
    (scaledField 4 18 offset).map (packBcond Form.bcond.pattern (BitVec.ofNat 4 cond.code))
  | .blRel offset => (scaledField 4 25 offset).map (packB26 Form.bl.pattern)

/-- The length of every instruction, in bytes. -/
@[expose]
public def instrLength : Nat :=
  4

/-- The bytes of a machine instruction, or `none` when it has no word. -/
@[expose]
public def encodeBytes (instr : MachInstr) : Option (List UInt8) :=
  (encode instr).map wordBytes

end Millipede.A64
