module

public import Millipede.Target.X64.Exec

@[expose] public section

/-!
# The modelled i386 instructions

The model covers the part of the 32-bit x86 instruction set, i386, that a code generator needs.
The machine has eight 32-bit general registers `eax` to `edi`, the instruction pointer `eip` and
the flags CF, ZF, SF and OF. Every instruction has 32-bit operand size except the byte and word
loads and stores, `movzx`, `setcc` and the system call `int 0x80`.

The following table gives each instruction's assembly and encoding.

| constructor | assembly (Intel syntax) | encoding |
|---|---|---|
| `movRR d s` | `mov d, s` | `89 /r` (mod = 11) |
| `movRI d imm` | `mov d, imm32` | `B8+r id` |
| `load d m` | `mov d, DWORD PTR m` | `8B /r` |
| `store m s` | `mov DWORD PTR m, s` | `89 /r` |
| `load8 d m` / `load16 d m` | `movzx d, BYTE/WORD PTR m` | `0F B6 /r` / `0F B7 /r` |
| `store8 m s` | `mov BYTE PTR m, s8` | `88 /r` |
| `store16 m s` | `mov WORD PTR m, s16` | `66 89 /r` |
| `lea d m` | `lea d, m` | `8D /r` |
| `aluRR op d s` | `add/or/adc/sbb/and/sub/xor/cmp d, s` | `01/09/11/19/21/29/31/39 /r` |
| `aluRI op d imm` | `op d, imm32` | `81 /0../7 id` |
| `aluRM op d m` | `op d, DWORD PTR m` | `03/0B/13/1B/23/2B/33/3B /r` |
| `imul d s` | `imul d, s` | `0F AF /r` |
| `imulI d s imm` | `imul d, s, imm32` | `69 /r id` |
| `mul s` | `mul s` (`edx:eax := eax * s`) | `F7 /4` |
| `div s` | `div s` (unsigned `edx:eax / s`) | `F7 /6` |
| `shiftI op d k` | `shl/shr/sar d, imm8` | `C1 /4,/5,/7 ib` |
| `shiftCL op d` | `shl/shr/sar d, cl` | `D3 /4,/5,/7` |
| `setcc c d` | `setCC d8` | `0F 90+cc /0` |
| `movzx d s` | `movzx d, s8` | `0F B6 /r` (mod = 11) |
| `jcc c rel` / `jcc8 c rel` | `jCC rel32` / `jCC rel8` | `0F 80+cc cd` / `70+cc cb` |
| `jmp rel` / `jmp8 rel` | `jmp rel32` / `jmp rel8` | `E9 cd` / `EB cb` |
| `call rel` | `call rel32` | `E8 cd` |
| `ret` | `ret` | `C3` |
| `push r` / `pop r` | `push r` / `pop r` | `50+r` / `58+r` |
| `int80` | `int 0x80` | `CD 80` |

A memory operand is `[base + disp32]` for any base register, encoded with mod = 10 and with the
SIB byte `24` for `esp`, `[base + index * scale + disp32]` with a SIB byte for any base and any
index but `esp`, or the absolute address `[disp32]`, encoded with mod = 00 and r/m = 101.
A byte-register field names `al cl dl bl ah ch dh bh` in that order, so the numbers 4 to 7 name
bits 8 to 15 of `eax` to `ebx`. Every instruction is encodable.

The condition codes are those of the x64 model, the 14 that depend only on CF, ZF, SF and OF.
-/

namespace Millipede.X86

open X64 (Cond)

/-- The eight general registers, in encoding order. -/
inductive Reg
  | eax | ecx | edx | ebx | esp | ebp | esi | edi
deriving DecidableEq, Repr, Inhabited

namespace Reg

/-- All registers, in encoding order. -/
def all : List Reg := [eax, ecx, edx, ebx, esp, ebp, esi, edi]

/-- The register number, which goes into ModRM, SIB or the opcode byte. -/
def lo : Reg → UInt8
  | eax => 0 | ecx => 1 | edx => 2 | ebx => 3 | esp => 4 | ebp => 5 | esi => 6 | edi => 7

/-- The register with number `b % 8`. -/
def ofBits (b : UInt8) : Reg :=
  match b &&& 7 with
  | 0 => eax | 1 => ecx | 2 => edx | 3 => ebx | 4 => esp | 5 => ebp | 6 => esi | _ => edi

@[simp] theorem ofBits_lo (r : Reg) : ofBits r.lo = r := by cases r <;> rfl

theorem lo_lt (r : Reg) : r.lo < 8 := by cases r <;> decide

/-- Whether this byte-register field names `ah ch dh bh`, bits 8 to 15 of a register. -/
def high : Reg → Bool
  | esp | ebp | esi | edi => true
  | _ => false

/-- The register whose byte this byte-register field names. -/
def byteBase : Reg → Reg
  | esp => eax | ebp => ecx | esi => edx | edi => ebx | r => r

/-- The name of the register. -/
def name : Reg → String
  | eax => "eax" | ecx => "ecx" | edx => "edx" | ebx => "ebx"
  | esp => "esp" | ebp => "ebp" | esi => "esi" | edi => "edi"

/-- The name of the byte register this field names. -/
def name8 : Reg → String
  | eax => "al" | ecx => "cl" | edx => "dl" | ebx => "bl"
  | esp => "ah" | ebp => "ch" | esi => "dh" | edi => "bh"

/-- The name of the low 16 bits of the register. -/
def name16 (r : Reg) : String := r.name.drop 1 |>.toString

end Reg

/-- An index register of a SIB byte: any register but `esp`, whose number there means "no
index". -/
abbrev Idx := {r : Reg // r ≠ .esp}

/-- The scale of an index register. -/
inductive Scale
  | s1 | s2 | s4 | s8
deriving DecidableEq, Repr, Inhabited

namespace Scale
/-- The 2-bit field of the SIB byte. -/
def bits : Scale → UInt8
  | s1 => 0 | s2 => 1 | s4 => 2 | s8 => 3
/-- The scale of a 2-bit field. -/
def ofBits (b : UInt8) : Scale :=
  match b &&& 3 with
  | 0 => s1 | 1 => s2 | 2 => s4 | _ => s8
/-- The factor. -/
def factor : Scale → UInt32
  | s1 => 1 | s2 => 2 | s4 => 4 | s8 => 8
@[simp] theorem ofBits_bits (s : Scale) : ofBits s.bits = s := by cases s <;> rfl
theorem bits_lt (s : Scale) : s.bits < 4 := by cases s <;> decide
end Scale

/-- A memory operand. -/
inductive Mem
  /-- `[base + disp]`. -/
  | base (b : Reg) (disp : UInt32)
  /-- `[base + index * scale + disp]`. -/
  | sib (b : Reg) (i : Idx) (sc : Scale) (disp : UInt32)
  /-- `[disp]`, an absolute address. -/
  | abs (disp : UInt32)
deriving DecidableEq, Repr, Inhabited

/-- A ModRM `r/m` operand, a register or memory. -/
inductive RM
  | reg (r : Reg)
  | mem (m : Mem)
deriving DecidableEq, Repr, Inhabited

/-- The two-operand integer operations, in the order of their `/digit`. -/
inductive Alu
  | add | or | adc | sbb | and | sub | xor | cmp
deriving DecidableEq, Repr, Inhabited

/-- The shifts. -/
inductive Shift
  | shl | shr | sar
deriving DecidableEq, Repr, Inhabited

/-- The modelled i386 instructions, whose assembly and encoding the module doc lists. -/
inductive Instr
  | movRR (dst src : Reg)
  | movRI (dst : Reg) (imm : UInt32)
  | load (dst : Reg) (m : Mem)
  | store (m : Mem) (src : Reg)
  | load8 (dst : Reg) (m : Mem)
  | load16 (dst : Reg) (m : Mem)
  | store8 (m : Mem) (src : Reg)
  | store16 (m : Mem) (src : Reg)
  | lea (dst : Reg) (m : Mem)
  | aluRR (op : Alu) (dst src : Reg)
  | aluRI (op : Alu) (dst : Reg) (imm : UInt32)
  | aluRM (op : Alu) (dst : Reg) (m : Mem)
  | imul (dst src : Reg)
  | imulI (dst src : Reg) (imm : UInt32)
  | mul (src : Reg)
  | div (src : Reg)
  | shiftI (op : Shift) (dst : Reg) (k : UInt8)
  | shiftCL (op : Shift) (dst : Reg)
  | setcc (c : Cond) (dst : Reg)
  | movzx (dst src : Reg)
  | jcc (c : Cond) (rel : UInt32)
  | jcc8 (c : Cond) (rel : UInt8)
  | jmp (rel : UInt32)
  | jmp8 (rel : UInt8)
  | call (rel : UInt32)
  | ret
  | push (r : Reg)
  | pop (r : Reg)
  | int80
deriving DecidableEq, Repr, Inhabited

/-- The mnemonic of the operation. -/
def Alu.name : Alu → String
  | .add => "add" | .or => "or" | .adc => "adc" | .sbb => "sbb" | .and => "and" | .sub => "sub"
  | .xor => "xor" | .cmp => "cmp"

/-- The mnemonic of the shift. -/
def Shift.name : Shift → String
  | .shl => "shl" | .shr => "shr" | .sar => "sar"

end Millipede.X86
