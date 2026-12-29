module

public import Std.Tactic.Do

/-!
# x86-64 instructions

The subset of x86-64 instructions that the selector emits, with symbolic jump targets and call
symbols. Every instruction operates on 64-bit operands unless its name says otherwise.
-/

namespace Millipede.X64

/-- A general-purpose register, numbered as the encoding numbers it. -/
public inductive Reg where
  | rax
  | rcx
  | rdx
  | rbx
  | rsp
  | rbp
  | rsi
  | rdi
  | r8
  | r9
  | r10
  | r11
  | r12
  | r13
  | r14
  | r15
  deriving DecidableEq, Repr, Inhabited

/-- The register's number in the encoding, 0 to 15. -/
@[expose]
public def Reg.num : Reg → Nat
  | .rax => 0
  | .rcx => 1
  | .rdx => 2
  | .rbx => 3
  | .rsp => 4
  | .rbp => 5
  | .rsi => 6
  | .rdi => 7
  | .r8 => 8
  | .r9 => 9
  | .r10 => 10
  | .r11 => 11
  | .r12 => 12
  | .r13 => 13
  | .r14 => 14
  | .r15 => 15

/-- A memory operand `[base + index * 2^scale + disp]`, with no index unless one is given. -/
public structure Mem where
  /-- the base register -/
  base : Reg
  /-- the signed displacement -/
  disp : Int
  /-- the index register and the log2 of its scale, 0 to 3 -/
  index : Option (Reg × Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- A condition code, as `jcc` and `setcc` test it. -/
public inductive Cond where
  /-- equal, ZF -/
  | e
  /-- not equal -/
  | ne
  /-- unsigned below, CF -/
  | b
  /-- unsigned below or equal -/
  | be
  /-- unsigned above -/
  | a
  /-- unsigned above or equal -/
  | ae
  /-- signed less, SF ≠ OF -/
  | l
  /-- signed less or equal, ZF or SF ≠ OF -/
  | le
  deriving DecidableEq, Repr, Inhabited

/-- A two-operand arithmetic or logical operation, `dst := dst op src`, which sets the flags. -/
public inductive AluOp where
  | add
  | sub
  | and
  | or
  | xor
  | cmp
  deriving DecidableEq, Repr, Inhabited

/-- A shift. -/
public inductive ShiftOp where
  | shl
  | shr
  | sar
  deriving DecidableEq, Repr, Inhabited

/-- An x86-64 instruction. A jump names a label local to its function, and a call names a
symbol, which the encoder turns into a relocation. -/
public inductive Instr where
  /-- `mov dst, src` between registers -/
  | movRR (dst src : Reg)
  /-- `mov dst32, src32`, which zero-extends the low 32 bits of `src` into `dst` -/
  | movRR32 (dst src : Reg)
  /-- `mov dst, imm`, with the shortest encoding of the immediate -/
  | movRI (dst : Reg) (imm : Nat)
  /-- `mov dst, qword [mem]` -/
  | load64 (dst : Reg) (src : Mem)
  /-- `mov dword dst, [mem]`, which zero-extends -/
  | load32 (dst : Reg) (src : Mem)
  /-- `movzx dst, word [mem]` -/
  | load16 (dst : Reg) (src : Mem)
  /-- `movzx dst, byte [mem]` -/
  | load8 (dst : Reg) (src : Mem)
  /-- `mov qword [mem], src` -/
  | store64 (dst : Mem) (src : Reg)
  /-- `mov dword [mem], src` -/
  | store32 (dst : Mem) (src : Reg)
  /-- `mov word [mem], src` -/
  | store16 (dst : Mem) (src : Reg)
  /-- `mov byte [mem], src` -/
  | store8 (dst : Mem) (src : Reg)
  /-- `lea dst, [mem]` -/
  | lea (dst : Reg) (src : Mem)
  /-- `op dst, src` between registers -/
  | aluRR (op : AluOp) (dst src : Reg)
  /-- `op dst, imm32`, sign-extended -/
  | aluRI (op : AluOp) (dst : Reg) (imm : Int)
  /-- `imul dst, src` -/
  | imulRR (dst src : Reg)
  /-- `xor edx, edx; div src`: unsigned divide `rdx:rax` by `src` -/
  | div (src : Reg)
  /-- `cqo; idiv src`: signed divide `rdx:rax`, with `rdx` the sign of `rax`, by `src` -/
  | idiv (src : Reg)
  /-- `mul src`: the unsigned product of `rax` and `src` into `rdx:rax` -/
  | mulR (src : Reg)
  /-- `op dst, cl` -/
  | shiftCL (op : ShiftOp) (dst : Reg)
  /-- `op dst, imm8` -/
  | shiftI (op : ShiftOp) (dst : Reg) (amount : Nat)
  /-- `rol dst32, cl` -/
  | rotl32CL (dst : Reg)
  /-- `rol dst32, imm8` (`0 < amount < 32`) -/
  | rotl32I (dst : Reg) (amount : Nat)
  /-- `not dst` -/
  | notR (dst : Reg)
  /-- `setcc dst8; movzx dst, dst8`: dst := 1 when the condition holds, else 0 -/
  | setcc (c : Cond) (dst : Reg)
  /-- `test a, b` -/
  | testRR (a b : Reg)
  /-- `push src` -/
  | push (src : Reg)
  /-- `pop dst` -/
  | pop (dst : Reg)
  /-- a label, which encodes to no bytes -/
  | label (l : Nat)
  /-- `jmp label` -/
  | jmp (l : Nat)
  /-- `jcc label` -/
  | jcc (c : Cond) (l : Nat)
  /-- `call sym`, a relative call relocated against the symbol -/
  | call (sym : String)
  /-- `ret` -/
  | ret
  /-- `syscall` -/
  | syscall
  /-- `lea dst, [rip + disp]` with the address of `sym` plus `addend`, which the encoder turns into
  a relocation; position-independent code reaches its data through it -/
  | leaSym (dst : Reg) (sym : String) (addend : Int)
  deriving DecidableEq, Repr, Inhabited

end Millipede.X64
