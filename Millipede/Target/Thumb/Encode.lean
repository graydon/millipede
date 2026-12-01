module

public import Millipede.Target.Thumb.Instr
public import Millipede.Core.LE

@[expose] public section

/-!
# The Thumb-2 encoder

The encoder emits the 32-bit encoding of every instruction that has one, and the 16-bit encoding
of `bx` and `svc`, which have no other. A 32-bit encoding is two halfwords, and `encN` gives it as
the number `hw1 * 2^16 + hw2`, the sum of fixed bits and the operand fields at the positions of
the ARMv7-M manual, so the codec laws follow from linear arithmetic. `bytes` stores the first
halfword before the second, each little-endian. `scripts/targets/thumb-encode-check.sh` checks the
layouts against `llvm-mc`, `llvm-objdump` and GNU `objdump`.

A modified immediate `i:imm3:imm8` is placed with `i` at bit 26, `imm3` at bit 12 and `imm8` at
bit 0, and `movw` and `movt` split their 16-bit value into `imm4:i:imm3:imm8` with `imm4` at bit
16. The 24-bit field `S:J1:J2:imm10:imm11` of `b.w` and `bl` stores `S` at bit 26, `J1` at bit 13,
`J2` at bit 11, `imm10` at bit 16 and `imm11` at bit 0. The 20-bit
field `S:J2:J1:imm6:imm11` of a conditional branch stores its pieces at bits 26, 11, 13, 16 and
0. Each enumeration has a field value `bits` and a total inverse `ofBits`, which maps an
unallocated value to some constructor that the decoder's re-encoding check then rejects.
-/

namespace Millipede.Thumb

namespace DpOp
/-- The `op` field of the data-processing encodings. -/
def bits : DpOp → Nat
  | and => 0 | orr => 2 | eor => 4 | add => 8 | sub => 13 | rsb => 14
def ofBits (x : Nat) : DpOp :=
  match x with
  | 2 => orr | 4 => eor | 8 => add | 13 => sub | 14 => rsb | _ => and
@[simp] theorem ofBits_bits (o : DpOp) : ofBits o.bits = o := by cases o <;> rfl
end DpOp

namespace ShOp
/-- The shift `type` field. -/
def bits : ShOp → Nat
  | lsl => 0 | lsr => 1 | asr => 2
def ofBits (x : Nat) : ShOp :=
  match x with
  | 1 => lsr | 2 => asr | _ => lsl
@[simp] theorem ofBits_bits (o : ShOp) : ofBits o.bits = o := by cases o <;> rfl
end ShOp

namespace Cond
/-- The `cond` field. -/
def bits : Cond → Nat
  | eq => 0 | ne => 1 | cs => 2 | cc => 3 | mi => 4 | pl => 5 | vs => 6 | vc => 7
  | hi => 8 | ls => 9 | ge => 10 | lt => 11 | gt => 12 | le => 13
def ofBits (x : Nat) : Cond :=
  match x with
  | 1 => ne | 2 => cs | 3 => cc | 4 => mi | 5 => pl | 6 => vs | 7 => vc
  | 8 => hi | 9 => ls | 10 => ge | 11 => lt | 12 => gt | 13 => le | _ => eq
@[simp] theorem ofBits_bits (o : Cond) : ofBits o.bits = o := by cases o <;> rfl
theorem bits_lt (o : Cond) : o.bits < 14 := by cases o <;> decide
end Cond

namespace Width
/-- The `size` field of the loads and stores. -/
def bits : Width → Nat
  | b => 0 | h => 1 | w => 2
def ofBits (x : Nat) : Width :=
  match x with
  | 0 => b | 1 => h | _ => w
@[simp] theorem ofBits_bits (o : Width) : ofBits o.bits = o := by cases o <;> rfl
end Width

/-- A modified-immediate field `i:imm3:imm8` at its places in the word. -/
def encMod (imm : BitVec 12) : Nat :=
  imm.toNat / 2048 * 67108864 + imm.toNat / 256 % 8 * 4096 + imm.toNat % 256

/-- The 16-bit value of `movw` and `movt` at its places in the word. -/
def encW (imm : BitVec 16) : Nat :=
  imm.toNat / 4096 * 65536 + imm.toNat / 2048 % 2 * 67108864 + imm.toNat / 256 % 8 * 4096 +
    imm.toNat % 256

/-- The field `S:J1:J2:imm10:imm11` of `b.w` and `bl` at its places in the word. -/
def encBr (imm : BitVec 24) : Nat :=
  imm.toNat / 8388608 * 67108864 + imm.toNat / 2048 % 1024 * 65536 +
    imm.toNat / 4194304 % 2 * 8192 + imm.toNat / 2097152 % 2 * 2048 + imm.toNat % 2048

/-- The field `S:J2:J1:imm6:imm11` of a conditional branch at its places in the word. -/
def encBc (imm : BitVec 20) : Nat :=
  imm.toNat / 524288 * 67108864 + imm.toNat / 2048 % 64 * 65536 +
    imm.toNat / 131072 % 2 * 8192 + imm.toNat / 262144 % 2 * 2048 + imm.toNat % 2048

/-- The encoding of an instruction as a number: `hw1 * 2^16 + hw2` for a 32-bit encoding, and
the halfword for `bx` and `svc`. -/
def encN : Instr → Nat
  | .dpImm op s d n imm =>
    0xF0000000 + op.bits * 2097152 + s.toNat * 1048576 + n.toNat * 65536 + d.toNat * 256 +
      encMod imm
  | .dpReg op s d n m =>
    0xEA000000 + op.bits * 2097152 + s.toNat * 1048576 + n.toNat * 65536 + d.toNat * 256 + m.toNat
  | .addw sub d n imm =>
    0xF2000000 + sub.toNat * 0xA00000 + n.toNat * 65536 + d.toNat * 256 + encMod imm
  | .movImm s d imm => 0xF04F0000 + s.toNat * 1048576 + d.toNat * 256 + encMod imm
  | .movw top d imm => 0xF2400000 + top.toNat * 0x800000 + d.toNat * 256 + encW imm
  | .shImm op s d m sh =>
    0xEA4F0000 + s.toNat * 1048576 + sh.toNat / 4 * 4096 + d.toNat * 256 + sh.toNat % 4 * 64 +
      op.bits * 16 + m.toNat
  | .shReg op s d n m =>
    0xFA00F000 + op.bits * 2097152 + s.toNat * 1048576 + n.toNat * 65536 + d.toNat * 256 + m.toNat
  | .cmpImm neg n imm => 0xF1100F00 + (!neg).toNat * 0xA00000 + n.toNat * 65536 + encMod imm
  | .cmpReg neg n m => 0xEB100F00 + (!neg).toNat * 0xA00000 + n.toNat * 65536 + m.toNat
  | .mul _ d n m => 0xFB00F000 + n.toNat * 65536 + d.toNat * 256 + m.toNat
  | .div sg d n m => 0xFB90F0F0 + (!sg).toNat * 0x200000 + n.toNat * 65536 + d.toNat * 256 + m.toNat
  | .ldst ld wd t n imm =>
    0xF8800000 + wd.bits * 2097152 + ld.toNat * 1048576 + n.toNat * 65536 + t.toNat * 4096 +
      imm.toNat
  | .ldstReg ld wd t n m sh =>
    0xF8000000 + wd.bits * 2097152 + ld.toNat * 1048576 + n.toNat * 65536 + t.toNat * 4096 +
      sh.toNat * 16 + m.toNat
  | .b imm => 0xF0009000 + encBr imm
  | .bl imm => 0xF000D000 + encBr imm
  | .bcond c imm => 0xF0008000 + c.bits * 4194304 + encBc imm
  | .bx m => 0x4700 + m.toNat * 8
  | .svc => 0xDF00

/-- The bytes of an instruction: the first halfword then the second, each little-endian, or the
one halfword of `bx` and `svc`. -/
def bytes (i : Instr) : List UInt8 :=
  if i.wide then natBytes 2 (encN i / 65536) ++ natBytes 2 (encN i % 65536) else natBytes 2 (encN i)

/-- The length of an instruction's encoding. -/
def Instr.len (i : Instr) : Nat := if i.wide then 4 else 2

@[simp] theorem bytes_length (i : Instr) : (bytes i).length = i.len := by
  unfold bytes Instr.len; split <;> simp

end Millipede.Thumb
