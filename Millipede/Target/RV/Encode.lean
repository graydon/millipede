module

public import Millipede.Target.RV.Instr
public import Millipede.Backend.Encoding

/-!
# The shared RISC-V encoder

Every instruction of the subset is one 32-bit word, little-endian in memory. The shared encoder
defines the instruction shapes, forms, field packers, and encoding functions parameterized by
whether `slli` takes a 6-bit (`RV64`) or 5-bit (`RV32`) shift amount and by the load/store
patterns of the target's width type `W`.
-/

namespace Millipede.RV

open Millipede.Backend (immField simmField scaledField wordBytes)

/-- A machine instruction is either a plain instruction, a relative jump, or a relative conditional
branch. -/
public inductive MachInstr (W : Type) where
  /-- an instruction other than a label, jump, branch or call -/
  | plain (instr : Instr W)
  /-- `jal rd` to the instruction's own address plus `offset` -/
  | jalRel (rd : Reg) (offset : Int)
  /-- a conditional branch to the instruction's own address plus `offset` -/
  | branchRel (cond : Cond) (lhs rhs : Reg) (offset : Int)
  deriving DecidableEq, Repr, Inhabited

/-! ## Shapes and forms -/

/-- Instruction shapes specify where fields lie, with five-bit `rd` at bit 7, `rs1` at bit 15, and
`rs2` at bit 20. -/
public inductive Shape where
  /-- R format with `rd`, `rs1`, and `rs2` -/
  | r
  /-- I format with `rd`, `rs1`, and a 12-bit immediate at bit 20 -/
  | i
  /-- shift I format with `rd`, `rs1`, and a 5-bit or 6-bit amount at bit 20 -/
  | shift
  /-- S format with `rs1`, `rs2`, and a 12-bit immediate in bits 7 to 11 and 25 to 31 -/
  | s
  /-- B format with `rs1`, `rs2`, and a 12-bit offset in halfwords in bits 7 to 11 and 25 to 31 -/
  | b
  /-- U format with `rd` and a 20-bit immediate at bit 12 -/
  | u
  /-- J format with `rd` and a 20-bit offset in halfwords in bits 12 to 31 -/
  | j
  /-- format with no operand fields -/
  | fixed
  deriving DecidableEq, Repr

/-- `Shape.fieldsWith` returns the bit mask of a shape's fields; `shamt6` selects a 6-bit shift
field on RV64 or a 5-bit shift field on RV32. -/
@[expose]
public def Shape.fieldsWith (shamt6 : Bool) : Shape → BitVec 32
  | .r => 0x01FF8F80
  | .i => 0xFFFF8F80
  | .shift => if shamt6 then 0x03FF8F80 else 0x01FF8F80
  | .s => 0xFFFF8F80
  | .b => 0xFFFF8F80
  | .u => 0xFFFFFF80
  | .j => 0xFFFFFF80
  | .fixed => 0

/-- The bits a form fixes, every bit outside its fields. -/
@[expose]
public def Shape.maskWith (shamt6 : Bool) (shape : Shape) : BitVec 32 :=
  ~~~(shape.fieldsWith shamt6)

/-- A `Form` identifies one encoded instruction together with its operation, memory width, or branch
condition. -/
public inductive Form (W : Type) where
  | reg (op : RegOp)
  | imm (op : ImmOp)
  | slli
  | lui
  | load (width : W)
  | store (width : W)
  | branch (cond : Cond)
  | jal
  | ret
  | ecall
  deriving DecidableEq, Repr

/-- Every form for a given list of memory widths, in the order the decoder tries them. -/
@[expose]
public def Form.allOf {W : Type} (widths : List W) : List (Form W) :=
  [.reg .add, .reg .sub, .reg .and, .reg .or, .reg .xor, .reg .sll, .reg .srl, .reg .sltu,
      .reg .mul, .reg .mulhu, .reg .divu, .reg .remu, .reg .sra, .reg .slt, .reg .div, .reg .rem,
      .imm .addi, .imm .xori, .imm .sltiu, .slli, .lui] ++
    widths.map Form.load ++
    widths.map Form.store ++
    [.branch .eq, .branch .ne, .branch .ltu, .branch .geu, .jal, .ret, .ecall]

/-- The shape of a form. -/
@[expose]
public def Form.shape {W : Type} : Form W → Shape
  | .reg _ => .r
  | .imm _ | .load _ => .i
  | .slli => .shift
  | .lui => .u
  | .store _ => .s
  | .branch _ => .b
  | .jal => .j
  | .ret | .ecall => .fixed

/-- The bits a form fixes, given the target's load and store patterns. -/
@[expose]
public def Form.patternWith {W : Type} (loadPat storePat : W → BitVec 32) : Form W → BitVec 32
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
  | .load w => loadPat w
  | .store w => storePat w
  | .branch .eq => 0x00000063
  | .branch .ne => 0x00001063
  | .branch .ltu => 0x00006063
  | .branch .geu => 0x00007063
  | .jal => 0x0000006F
  | .ret => 0x00008067
  | .ecall => 0x00000073

/-- The bits a form fixes. -/
@[expose]
public def Form.maskWith {W : Type} (shamt6 : Bool) (form : Form W) : BitVec 32 :=
  form.shape.maskWith shamt6

/-! ## Fields -/

/-- A register's five-bit field. -/
@[expose]
public def Reg.bits (reg : Reg) : BitVec 5 :=
  BitVec.ofNat 5 reg.num

/-- A field placed at bit `pos` of a word. -/
@[expose]
public def place {n : Nat} (field : BitVec n) (pos : Nat) : BitVec 32 :=
  field.setWidth 32 <<< pos

/-- The word of shape R. -/
@[expose]
public def packR (pattern : BitVec 32) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place rs2 20

/-- The word of shape I. -/
@[expose]
public def packI (pattern : BitVec 32) (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place imm 20

/-- The word of a shift with `k`-bit shift amount. -/
@[expose]
public def packShift {k : Nat} (pattern : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec k) :
    BitVec 32 :=
  pattern ||| place rd 7 ||| place rs1 15 ||| place shamt 20

/-- `packS` encodes shape S with immediate bits 4 to 0 at bit 7 and bits 11 to 5 at bit 25. -/
@[expose]
public def packS (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rs1 15 ||| place rs2 20 ||| place (imm.extractLsb' 0 5) 7 |||
    place (imm.extractLsb' 5 7) 25

/-- `packB` encodes shape B with offset bit 11 at bit 7, bits 4 to 1 at bit 8, bits 10 to 5 at bit
25, and bit 12 at bit 31. -/
@[expose]
public def packB (pattern : BitVec 32) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  pattern ||| place rs1 15 ||| place rs2 20 ||| place (imm.extractLsb' 10 1) 7 |||
    place (imm.extractLsb' 0 4) 8 |||
    place (imm.extractLsb' 4 6) 25 |||
    place (imm.extractLsb' 11 1) 31

/-- The word of shape U. -/
@[expose]
public def packU (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 :=
  pattern ||| place rd 7 ||| place imm 12

/-- `packJ` encodes shape J with offset bits 19 to 12 at bit 12, bit 11 at bit 20, bits 10 to 1 at
bit 21, and bit 20 at bit 31. -/
@[expose]
public def packJ (pattern : BitVec 32) (rd : BitVec 5) (imm : BitVec 20) : BitVec 32 :=
  pattern ||| place rd 7 ||| place (imm.extractLsb' 11 8) 12 ||| place (imm.extractLsb' 10 1) 20 |||
    place (imm.extractLsb' 0 10) 21 |||
    place (imm.extractLsb' 19 1) 31

/-! ## Words -/

/-- The word of a plain instruction, or `none` for a jump, call, label or operand out of range. -/
@[expose]
public def encodeInstrWith {W : Type} (shamt6 : Bool) (loadPat storePat : W → BitVec 32) :
    Instr W → Option (BitVec 32)
  | .reg op dst lhs rhs =>
    some (packR ((Form.reg op).patternWith loadPat storePat) dst.bits lhs.bits rhs.bits)
  | .imm op dst src imm => do
    pure (packI ((Form.imm op).patternWith loadPat storePat) dst.bits src.bits (← simmField 11 imm))
  | .slli dst src shamt => do
    let shamtBits := if shamt6 then 6 else 5
    pure
        (packShift ((Form.slli (W := W)).patternWith loadPat storePat) dst.bits src.bits
          (← immField shamtBits shamt))
  | .lui dst imm => do
    pure (packU ((Form.lui (W := W)).patternWith loadPat storePat) dst.bits (← simmField 19 imm))
  | .load width dst base offset => do
    pure
        (packI ((Form.load width).patternWith loadPat storePat) dst.bits base.bits
          (← simmField 11 offset))
  | .store width src base offset => do
    pure
        (packS ((Form.store width).patternWith loadPat storePat) base.bits src.bits
          (← simmField 11 offset))
  | .label _ => none
  | .j _ => none
  | .branch _ _ _ _ => none
  | .call _ => none
  | .ret => some ((Form.ret (W := W)).patternWith loadPat storePat)
  | .ecall => some ((Form.ecall (W := W)).patternWith loadPat storePat)

/-- The word of a machine instruction, if any; a jump or branch holds its offset in halfwords. -/
@[expose]
public def encodeWith {W : Type} (shamt6 : Bool) (loadPat storePat : W → BitVec 32) :
    MachInstr W → Option (BitVec 32)
  | .plain instr => encodeInstrWith shamt6 loadPat storePat instr
  | .jalRel rd offset =>
    (scaledField 2 19 offset).map (packJ ((Form.jal (W := W)).patternWith loadPat storePat) rd.bits)
  | .branchRel cond lhs rhs offset =>
    (scaledField 2 11 offset).map
      (packB ((Form.branch cond).patternWith loadPat storePat) lhs.bits rhs.bits)

/-- The length of every instruction, in bytes. -/
@[expose]
public def instrLength : Nat :=
  4

/-- The bytes of a machine instruction, or `none` when it has no word. -/
@[expose]
public def encodeBytesWith {W : Type} (shamt6 : Bool) (loadPat storePat : W → BitVec 32)
    (instr : MachInstr W) : Option (List UInt8) :=
  (encodeWith shamt6 loadPat storePat instr).map wordBytes

end Millipede.RV
