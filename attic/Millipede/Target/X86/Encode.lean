module

public import Millipede.Target.X86.Instr
public import Millipede.Target.X64.Laws

@[expose] public section

/-!
# The i386 encoder

`encode` gives the one canonical byte sequence of each instruction, as tabled in `Instr.lean`.
Every instruction of the subset is encodable, so the `Isa` encoder is `some ∘ encode`. The
canonical choices are these:

* A register-to-register `mov` and the register forms of the ALU operations use the `r/m, reg`
  opcodes such as `89` and `01`, while the memory forms of the ALU operations use the `reg, r/m`
  opcodes such as `03`.
* A memory operand `[base + disp32]` or `[base + index * scale + disp32]` always uses mod = 10
  with a 32-bit displacement, and `[base + disp32]` takes the SIB byte `24` exactly when the base
  is `esp`.
* An ALU immediate always uses `81 /digit` with a 32-bit immediate, never `83 ib`.
* `setcc` has 0 in the `reg` field of its ModRM byte, which the processor ignores.

The ModRM byte, the little-endian 32-bit fields and their laws are those of the x64 encoder.
-/

namespace Millipede.X86

open X64 (modrm le32 Cond)

/-- The ModRM byte, the optional SIB byte and the displacement, for the 3-bit field `reg`. -/
def encModRM (reg : UInt8) : RM → List UInt8
  | .reg r => [modrm 3 reg r.lo]
  | .mem (.base b d) => modrm 2 reg b.lo :: ((if b = .esp then [0x24] else []) ++ le32 d)
  | .mem (.sib b i sc d) => modrm 2 reg 4 :: modrm sc.bits i.1.lo b.lo :: le32 d
  | .mem (.abs d) => modrm 0 reg 5 :: le32 d

namespace Alu
/-- The `/digit` of the `81 /digit id` form, which is also bits 3 to 5 of the other opcodes. -/
def digit : Alu → UInt8
  | add => 0 | or => 1 | adc => 2 | sbb => 3 | and => 4 | sub => 5 | xor => 6 | cmp => 7
/-- The inverse of `digit`. -/
def ofDigit (b : UInt8) : Alu :=
  match b &&& 7 with
  | 0 => add | 1 => or | 2 => adc | 3 => sbb | 4 => and | 5 => sub | 6 => xor | _ => cmp
@[simp] theorem ofDigit_digit (op : Alu) : ofDigit op.digit = op := by cases op <;> rfl
theorem digit_lt (op : Alu) : op.digit < 8 := by cases op <;> decide
/-- The opcode of the `op r/m32, r32` form. -/
def rr (op : Alu) : UInt8 := op.digit * 8 + 1
/-- The opcode of the `op r32, r/m32` form. -/
def rm (op : Alu) : UInt8 := op.digit * 8 + 3
/-- All ALU operations. -/
def all : List Alu := [add, or, adc, sbb, and, sub, xor, cmp]
end Alu

namespace Shift
/-- The `/digit` of `C1 /digit` and `D3 /digit`. -/
def digit : Shift → UInt8
  | shl => 4 | shr => 5 | sar => 7
/-- The inverse of `digit`. -/
def ofDigit (b : UInt8) : Option Shift :=
  if b = 4 then some shl else if b = 5 then some shr else if b = 7 then some sar else none
@[simp] theorem ofDigit_digit (op : Shift) : ofDigit op.digit = some op := by cases op <;> rfl
theorem digit_lt (op : Shift) : op.digit < 8 := by cases op <;> decide
end Shift

/-- The encoder, which gives the canonical bytes of each instruction. -/
def encode : Instr → List UInt8
  | .movRR d s => 0x89 :: encModRM s.lo (.reg d)
  | .movRI d imm => (0xB8 + d.lo) :: le32 imm
  | .load d m => 0x8B :: encModRM d.lo (.mem m)
  | .store m s => 0x89 :: encModRM s.lo (.mem m)
  | .load8 d m => 0x0F :: 0xB6 :: encModRM d.lo (.mem m)
  | .load16 d m => 0x0F :: 0xB7 :: encModRM d.lo (.mem m)
  | .store8 m s => 0x88 :: encModRM s.lo (.mem m)
  | .store16 m s => 0x66 :: 0x89 :: encModRM s.lo (.mem m)
  | .lea d m => 0x8D :: encModRM d.lo (.mem m)
  | .aluRR op d s => op.rr :: encModRM s.lo (.reg d)
  | .aluRI op d imm => 0x81 :: (encModRM op.digit (.reg d) ++ le32 imm)
  | .aluRM op d m => op.rm :: encModRM d.lo (.mem m)
  | .imul d s => 0x0F :: 0xAF :: encModRM d.lo (.reg s)
  | .imulI d s imm => 0x69 :: (encModRM d.lo (.reg s) ++ le32 imm)
  | .mul s => 0xF7 :: encModRM 4 (.reg s)
  | .div s => 0xF7 :: encModRM 6 (.reg s)
  | .shiftI op d k => 0xC1 :: (encModRM op.digit (.reg d) ++ [k])
  | .shiftCL op d => 0xD3 :: encModRM op.digit (.reg d)
  | .setcc c d => [0x0F, 0x90 + c.code, modrm 3 0 d.lo]
  | .movzx d s => 0x0F :: 0xB6 :: encModRM d.lo (.reg s)
  | .jcc c rel => 0x0F :: (0x80 + c.code) :: le32 rel
  | .jcc8 c rel => [0x70 + c.code, rel]
  | .jmp rel => 0xE9 :: le32 rel
  | .jmp8 rel => [0xEB, rel]
  | .call rel => 0xE8 :: le32 rel
  | .ret => [0xC3]
  | .push r => [0x50 + r.lo]
  | .pop r => [0x58 + r.lo]
  | .int80 => [0xCD, 0x80]

end Millipede.X86
