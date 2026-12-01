module

public import Millipede.Target.M68k.Instr

@[expose] public section

/-!
# The 68020 encoder

An instruction is a sequence of 16-bit words, the operation word followed by its extension
words, and `words` gives them as numbers below `2^16`. The operation word is the sum of fixed
bits and the operand fields at their places in the 68020 manual, so that the codec laws follow
from linear arithmetic. The machine is big-endian, so `bytes` stores each word high byte first.
`scripts/targets/m68k-encode-check.sh` checks the layouts against GNU `as`, `llvm-mc` and GNU `objdump`.

An effective address contributes its mode and register fields to the operation word and its
extension words after it, and an instruction with two operands, `move`, gives the source's
extension words before the destination's. A long immediate or absolute address is two words,
high half first, and a byte immediate is a word whose high byte is zero. The brief extension
word of the indexed mode holds the index register's kind at bit 15, its number at bit 12, its
size at bit 11, the scale at bit 9 and the displacement in the low byte. Each enumeration has a
field value `bits` and a total inverse `ofBits`, which maps an unallocated value to some
constructor that the decoder's re-encoding check then rejects.
-/

namespace Millipede.M68k

namespace Size
/-- The size field of `move`: 1 for a byte, 3 for a word and 2 for a long. -/
def moveBits : Size → Nat
  | b => 1 | w => 3 | l => 2
def ofMoveBits (x : Nat) : Size :=
  match x with
  | 1 => b | 3 => w | _ => l
/-- The size field of the other instructions: 0, 1 and 2. -/
def bits : Size → Nat
  | b => 0 | w => 1 | l => 2
def ofBits (x : Nat) : Size :=
  match x with
  | 0 => b | 1 => w | _ => l
@[simp] theorem ofMoveBits_moveBits (o : Size) : ofMoveBits o.moveBits = o := by cases o <;> rfl
@[simp] theorem ofBits_bits (o : Size) : ofBits o.bits = o := by cases o <;> rfl
end Size

namespace Cond
/-- The condition field. -/
def bits : Cond → Nat
  | t => 0 | f => 1 | hi => 2 | ls => 3 | cc => 4 | cs => 5 | ne => 6 | eq => 7
  | vc => 8 | vs => 9 | pl => 10 | mi => 11 | ge => 12 | lt => 13 | gt => 14 | le => 15
def ofBits (x : Nat) : Cond :=
  match x with
  | 1 => f | 2 => hi | 3 => ls | 4 => cc | 5 => cs | 6 => ne | 7 => eq | 8 => vc | 9 => vs
  | 10 => pl | 11 => mi | 12 => ge | 13 => lt | 14 => gt | 15 => le | _ => t
@[simp] theorem ofBits_bits (o : Cond) : ofBits o.bits = o := by cases o <;> rfl
end Cond

namespace AluOp
/-- The top four bits of the operation word of the register form. -/
def bits : AluOp → Nat
  | add => 13 | sub => 9 | and => 12 | or => 8 | eor => 11 | cmp => 11
/-- Bits 11 to 9 of the operation word of the immediate form. -/
def immBits : AluOp → Nat
  | or => 0 | and => 1 | sub => 2 | add => 3 | eor => 5 | cmp => 6
def ofImmBits (x : Nat) : AluOp :=
  match x with
  | 1 => and | 2 => sub | 3 => add | 5 => eor | 6 => cmp | _ => or
@[simp] theorem ofImmBits_immBits (o : AluOp) : ofImmBits o.immBits = o := by cases o <;> rfl
end AluOp

namespace ShOp
/-- The shift type and direction fields, as `type * 2 + direction`. -/
def bits : ShOp → Nat
  | asr => 0 | lsr => 2 | lsl => 3 | ror => 6 | rol => 7
def ofBits (x : Nat) : ShOp :=
  match x with
  | 2 => lsr | 3 => lsl | 6 => ror | 7 => rol | _ => asr
@[simp] theorem ofBits_bits (o : ShOp) : ofBits o.bits = o := by cases o <;> rfl
end ShOp

namespace ExtK
/-- Bits 8 to 6 of `ext` with bit 8 of `extb`, as `0x4880 + bits * 64`. -/
def bits : ExtK → Nat
  | bw => 2 | wl => 3 | bl => 7
end ExtK

/-- The brief extension word of an index register and a displacement. -/
def Xn.word (x : Xn) (d : BitVec 8) : Nat :=
  x.addr.toNat * 32768 + x.r.toNat * 4096 + x.long.toNat * 2048 + x.scale.toNat * 512 + d.toNat

namespace Ea

/-- The mode field. -/
def mode : Ea → Nat
  | dr _ => 0 | ar _ => 1 | ind _ => 2 | disp .. => 5 | idx .. => 6 | abs _ => 7 | imm _ => 7

/-- The register field. -/
def reg : Ea → Nat
  | dr n | ar n | ind n | disp n _ | idx n .. => n.toNat
  | abs _ => 1
  | imm _ => 4

/-- The mode and register fields as the low six bits of an operation word. -/
def field (e : Ea) : Nat := e.mode * 8 + e.reg

/-- The extension words of an operand of size `sz`. -/
def ext (sz : Size) : Ea → List Nat
  | disp _ d => [d.toNat]
  | idx _ x d => [x.word d]
  | abs a => [a.toNat / 65536, a.toNat % 65536]
  | imm v => if sz = .l then [v.toNat / 65536, v.toNat % 65536] else [v.toNat % 65536]
  | _ => []

end Ea

/-- The displacement field in the operation word and the extension words of a displacement. -/
def Disp.enc : Disp → Nat × List Nat
  | .b d => (d.toNat, [])
  | .w d => (0, [d.toNat])
  | .l d => (255, [d.toNat / 65536, d.toNat % 65536])

/-- The operation word of an instruction. -/
def opword : Instr → Nat
  | .move sz s d => sz.moveBits * 4096 + d.reg * 512 + d.mode * 64 + s.field
  | .movea sz s a => sz.moveBits * 4096 + a.toNat * 512 + 64 + s.field
  | .moveq d v => 0x7000 + d.toNat * 512 + v.toNat
  | .lea s a => 0x41C0 + a.toNat * 512 + s.field
  | .alu op s d =>
    match op with
    | .eor => 0xB180 + s.reg * 512 + d.toNat
    | _ => op.bits * 4096 + d.toNat * 512 + 128 + s.field
  | .aluImm op _ d => op.immBits * 512 + 128 + d.toNat
  | .addq sub q d => 0x5080 + q.toNat * 512 + sub.toNat * 256 + d.field
  | .addx sub s d => 0xD180 - sub.toNat * 0x4000 + d.toNat * 512 + s.toNat
  | .neg d => 0x4480 + d.toNat
  | .not d => 0x4680 + d.toNat
  | .swap d => 0x4840 + d.toNat
  | .shImm op q d => 0xE080 + q.toNat * 512 + op.bits / 2 * 8 + op.bits % 2 * 256 + d.toNat
  | .shReg op c d => 0xE0A0 + c.toNat * 512 + op.bits / 2 * 8 + op.bits % 2 * 256 + d.toNat
  | .mul _ s _ => 0x4C00 + s.field
  | .divu s _ => 0x4C40 + s.field
  | .ext k d => 0x4800 + k.bits * 64 + d.toNat
  | .tst sz s => 0x4A00 + sz.bits * 64 + s.field
  | .scc c d => 0x50C0 + c.bits * 256 + d.toNat
  | .bcc c disp => 0x6000 + c.bits * 256 + disp.enc.1
  | .bsr disp => 0x6100 + disp.enc.1
  | .jsr s => 0x4E80 + s.field
  | .jmp s => 0x4EC0 + s.field
  | .rts => 0x4E75
  | .link a _ => 0x4E50 + a.toNat
  | .unlk a => 0x4E58 + a.toNat
  | .trap => 0x4E40

/-- The extension words of an instruction. -/
def extWords : Instr → List Nat
  | .move sz s d => s.ext sz ++ d.ext sz
  | .movea sz s _ | .tst sz s => s.ext sz
  | .alu op s _ => if op = .eor then [] else s.ext .l
  | .lea s _ | .jsr s | .jmp s | .addq _ _ s => s.ext .l
  | .aluImm _ v _ => [v.toNat / 65536, v.toNat % 65536]
  | .mul sg s d => (d.toNat * 4096 + sg.toNat * 2048) :: s.ext .l
  | .divu s d => (d.toNat * 4096 + d.toNat) :: s.ext .l
  | .bcc _ disp | .bsr disp => disp.enc.2
  | .link _ d => [d.toNat]
  | _ => []

/-- The words of an instruction, the operation word and its extension words. -/
def words (i : Instr) : List Nat := opword i :: extWords i

/-- The two bytes of a word, high byte first. -/
def wordBytes (w : Nat) : List UInt8 := [UInt8.ofNat (w / 256), UInt8.ofNat w]

/-- The bytes of an instruction, each word high byte first. -/
def bytes (i : Instr) : List UInt8 := (words i).flatMap wordBytes

end Millipede.M68k
