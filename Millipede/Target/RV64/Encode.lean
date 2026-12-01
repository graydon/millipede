module

public import Millipede.Target.RV64.Instr
public import Millipede.Core.LE

@[expose] public section

/-!
# The RV64 encoder

Every instruction is one 32-bit word, the sum of a 7-bit major opcode, function fields and the
operand fields at the positions of the RISC-V unprivileged specification, and `bytes` stores the
word little-endian. The word is computed on `Nat`, so that the codec laws follow from linear
arithmetic. `scripts/targets/rv64-encode-check.sh` checks the layouts against `llvm-mc` and
`llvm-objdump`.

The immediates of the store, branch and `jal` formats are split across the word. A store places
bits 11 to 5 of its offset at 25 and bits 4 to 0 at 7. A branch field `imm` holds bits 12 to 1 of
the offset, and the word holds offset bit 12 at 31, bits 10 to 5 at 25, bits 4 to 1 at 8 and bit
11 at 7. A `jal` field holds bits 20 to 1, and the word holds bit 20 at 31, bits 10 to 1 at 21,
bit 11 at 20 and bits 19 to 12 at 12. Each enumeration has a field value `bits` and a total
inverse `ofBits`, which maps an unallocated value to some constructor that the decoder's
re-encoding check then rejects.
-/

namespace Millipede.RV64

namespace AluOp
/-- Bit 30 of the word, the high bit of `funct7`, followed by `funct3`. -/
def bits : AluOp → BitVec 4
  | add => 0 | sub => 8 | sll => 1 | slt => 2 | sltu => 3 | xor => 4 | srl => 5 | sra => 13
  | or => 6 | and => 7
def ofBits (x : BitVec 4) : AluOp :=
  match x.toNat with
  | 8 => sub | 1 => sll | 2 => slt | 3 => sltu | 4 => xor | 5 => srl | 13 => sra | 6 => or
  | 7 => and | _ => add
theorem ofBits_of_eq {x : BitVec 4} {o : AluOp} (h : x = o.bits) : ofBits x = o := by
  subst h; cases o <;> rfl
end AluOp

namespace MulOp
/-- The `funct3` field. -/
def bits : MulOp → BitVec 3
  | mul => 0 | mulh => 1 | mulhsu => 2 | mulhu => 3 | div => 4 | divu => 5 | rem => 6 | remu => 7
def ofBits (x : BitVec 3) : MulOp :=
  match x.toNat with
  | 1 => mulh | 2 => mulhsu | 3 => mulhu | 4 => div | 5 => divu | 6 => rem | 7 => remu
  | _ => mul
theorem ofBits_of_eq {x : BitVec 3} {o : MulOp} (h : x = o.bits) : ofBits x = o := by
  subst h; cases o <;> rfl
end MulOp

namespace ImmOp
/-- The `funct3` field. -/
def bits : ImmOp → BitVec 3
  | addi => 0 | slti => 2 | sltiu => 3 | xori => 4 | ori => 6 | andi => 7
def ofBits (x : BitVec 3) : ImmOp :=
  match x.toNat with
  | 2 => slti | 3 => sltiu | 4 => xori | 6 => ori | 7 => andi | _ => addi
theorem ofBits_of_eq {x : BitVec 3} {o : ImmOp} (h : x = o.bits) : ofBits x = o := by
  subst h; cases o <;> rfl
end ImmOp

namespace ShOp
/-- The `funct3` field. -/
def bits : ShOp → BitVec 3
  | slli => 1 | srli => 5 | srai => 5
/-- Whether bit 30 of the word is set, which makes a right shift arithmetic. -/
def arith : ShOp → Bool
  | srai => true | _ => false
/-- The right shift that bit 30 selects. -/
def ofBit (b : Bool) : ShOp := if b then srai else srli
theorem ofBit_of_eq {b : Bool} {o : ShOp} (ho : o ≠ slli) (h : b = o.arith) : ofBit b = o := by
  subst h; cases o <;> simp_all [ofBit, arith]
end ShOp

namespace BrCond
/-- The `funct3` field. -/
def bits : BrCond → BitVec 3
  | beq => 0 | bne => 1 | blt => 4 | bge => 5 | bltu => 6 | bgeu => 7
def ofBits (x : BitVec 3) : BrCond :=
  match x.toNat with
  | 1 => bne | 4 => blt | 5 => bge | 6 => bltu | 7 => bgeu | _ => beq
theorem ofBits_of_eq {x : BitVec 3} {o : BrCond} (h : x = o.bits) : ofBits x = o := by
  subst h; cases o <;> rfl
end BrCond

namespace Width
/-- The low two bits of `funct3`, the base-2 logarithm of the width. -/
def bits : Width → BitVec 2
  | b => 0 | h => 1 | w => 2 | d => 3
def ofBits (x : BitVec 2) : Width :=
  match x.toNat with
  | 0 => b | 1 => h | 2 => w | _ => d
theorem ofBits_of_eq {x : BitVec 2} {o : Width} (h : x = o.bits) : ofBits x = o := by
  subst h; cases o <;> rfl
end Width

/-- The split offset field of a store at its places in the word: bits 4 to 0 at 7 and bits 11 to
5 at 25. -/
def encS (imm : BitVec 12) : Nat := imm.toNat % 32 * 128 + imm.toNat / 32 * 33554432

/-- The split offset field of a branch at its places in the word: field bit 10 at 7, bits 3 to 0
at 8, bits 9 to 4 at 25 and bit 11 at 31. -/
def encB (imm : BitVec 12) : Nat :=
  imm.toNat / 1024 % 2 * 128 + imm.toNat % 16 * 256 + imm.toNat / 16 % 64 * 33554432 +
    imm.toNat / 2048 * 2147483648

/-- The split offset field of `jal` at its places in the word: field bits 18 to 11 at 12, bit 10
at 20, bits 9 to 0 at 21 and bit 19 at 31. -/
def encJ (imm : BitVec 20) : Nat :=
  imm.toNat / 2048 % 256 * 4096 + imm.toNat / 1024 % 2 * 1048576 + imm.toNat % 1024 * 2097152 +
    imm.toNat / 524288 * 2147483648

/-- The instruction word of an instruction as a number, the sum of its fields at their places. -/
def encN : Instr → Nat
  | .lui d imm => 0x37 + d.toNat * 128 + imm.toNat * 4096
  | .auipc d imm => 0x17 + d.toNat * 128 + imm.toNat * 4096
  | .opImm op d s imm =>
    0x13 + d.toNat * 128 + op.bits.toNat * 4096 + s.toNat * 32768 + imm.toNat * 1048576
  | .shImm op d s sh =>
    0x13 + d.toNat * 128 + op.bits.toNat * 4096 + s.toNat * 32768 + sh.toNat * 1048576 +
      op.arith.toNat * 1073741824
  | .addiw d s imm => 0x1B + d.toNat * 128 + s.toNat * 32768 + imm.toNat * 1048576
  | .op op d s t =>
    0x33 + d.toNat * 128 + op.bits.toNat % 8 * 4096 + s.toNat * 32768 + t.toNat * 1048576 +
      op.bits.toNat / 8 * 1073741824
  | .mop op d s t =>
    0x33 + d.toNat * 128 + op.bits.toNat * 4096 + s.toNat * 32768 + t.toNat * 1048576 + 33554432
  | .load wd u d s imm =>
    0x03 + d.toNat * 128 + wd.bits.toNat * 4096 + u.toNat * 16384 + s.toNat * 32768 +
      imm.toNat * 1048576
  | .store wd t s imm =>
    0x23 + wd.bits.toNat * 4096 + s.toNat * 32768 + t.toNat * 1048576 + encS imm
  | .jal d imm => 0x6F + d.toNat * 128 + encJ imm
  | .jalr d s imm => 0x67 + d.toNat * 128 + s.toNat * 32768 + imm.toNat * 1048576
  | .branch c s t imm =>
    0x63 + c.bits.toNat * 4096 + s.toNat * 32768 + t.toNat * 1048576 + encB imm
  | .ecall => 0x73

/-- The instruction word of an instruction. -/
def encode (i : Instr) : BitVec 32 := BitVec.ofNat 32 (encN i)

/-- The four bytes of an instruction, little-endian. -/
def bytes (i : Instr) : List UInt8 := natBytes 4 (encode i).toNat

@[simp] theorem bytes_length (i : Instr) : (bytes i).length = 4 := natBytes_length _ _

end Millipede.RV64
