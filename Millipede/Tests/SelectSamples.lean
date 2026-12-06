module

public import Millipede.Compile.LinSyntax
public import Millipede.Target.X64.Instr

/-!
# Sample Lin functions for selection

Lin functions after a hand-made register allocation, which `scripts/test-select.sh` selects,
assembles, writes as an ELF object and calls from C, comparing each result with the value C
computes. Each sample exercises a group of patterns: parameters arriving in other locations than
the convention's, the division and shift patterns over the registers they borrow, arguments and
parameters on the stack, a cycle of argument moves, the frame's data block, a system call,
compares and branches, and wide immediates. Values live across a call sit in callee-saved
registers or spill slots, as an allocator must place them.
-/

@[expose] public section

namespace Millipede.Tests.SelectSamples

open Millipede.Lin (Loc Operand Instr Fn Module)
open Millipede.X64 (Reg)

/-- A register location. -/
abbrev R (r : Reg) : Loc Reg := .reg r

/-- A register operand. -/
abbrev rg (r : Reg) : Operand (Loc Reg) := .loc (.reg r)

/-- A stack slot operand. -/
abbrev sl (n : Nat) : Operand (Loc Reg) := .loc (.stack n)

/-- An immediate operand. -/
abbrev im (value : Nat) : Operand (Loc Reg) := .imm value

/-- `mp_add3(a, b, c) = a + b + c`, with its parameters in `rbx`, `rax` and a spill slot. -/
def add3 : Fn (Loc Reg) where
  name := "mp_add3"
  params := [R .rbx, R .rax, .stack 0]
  results := 1
  dataBytes := 0
  stackSlots := 1
  code := [.bin (R .rbx) .add (rg .rbx) (rg .rax), .bin (R .rbx) .add (rg .rbx) (sl 0),
           .ret [rg .rbx]]

/-- `mp_divrem(a, b) = (a / b, a % b)`, zero for both when `b` is zero, with the dividend in
`rdx` and the divisor in `rax`, the registers the division pattern borrows. -/
def divrem : Fn (Loc Reg) where
  name := "mp_divrem"
  params := [R .rdx, R .rax]
  results := 2
  dataBytes := 0
  stackSlots := 1
  code := [.bin (R .rcx) .udiv (rg .rdx) (rg .rax), .bin (.stack 0) .urem (rg .rdx) (rg .rax),
           .ret [rg .rcx, sl 0]]

/-- `mp_shifts(x, n) = (x << n) ^ (x >> (n + 1))`, with `x` in `rcx`, the register a shift by a
register count borrows. -/
def shifts : Fn (Loc Reg) where
  name := "mp_shifts"
  params := [R .rcx, R .rdi]
  results := 1
  dataBytes := 0
  stackSlots := 0
  code := [.bin (R .rsi) .shl (rg .rcx) (rg .rdi), .bin (R .rdx) .add (rg .rdi) (im 1),
           .bin (R .rcx) .shr (rg .rcx) (rg .rdx), .bin (R .rax) .bxor (rg .rsi) (rg .rcx),
           .ret [rg .rax]]

/-- `mp_sum8(a1, …, a8)`, the sum of `i * ai`, with two parameters arriving on the stack. -/
def sum8 : Fn (Loc Reg) where
  name := "mp_sum8"
  params := [R .rdi, R .rsi, R .rdx, R .rcx, R .r8, R .r9, .stack 0, R .rax]
  results := 1
  dataBytes := 0
  stackSlots := 2
  code := [.mov (.stack 1) (rg .rdi),
           .bin (R .rsi) .mul (rg .rsi) (im 2), .bin (.stack 1) .add (sl 1) (rg .rsi),
           .bin (R .rdx) .mul (rg .rdx) (im 3), .bin (.stack 1) .add (sl 1) (rg .rdx),
           .bin (R .rcx) .mul (rg .rcx) (im 4), .bin (.stack 1) .add (sl 1) (rg .rcx),
           .bin (R .r8) .mul (rg .r8) (im 5), .bin (.stack 1) .add (sl 1) (rg .r8),
           .bin (R .r9) .mul (rg .r9) (im 6), .bin (.stack 1) .add (sl 1) (rg .r9),
           .bin (.stack 0) .mul (sl 0) (im 7), .bin (.stack 1) .add (sl 1) (sl 0),
           .bin (R .rax) .mul (rg .rax) (im 8), .bin (R .rax) .add (rg .rax) (sl 1),
           .ret [rg .rax]]

/-- `mp_call8(x) = c_sum8(x, x+1, …, x+7) + x`, which passes two arguments on the stack and keeps
`x` in `rbx` across the call. -/
def call8 : Fn (Loc Reg) where
  name := "mp_call8"
  params := [R .rbx]
  results := 1
  dataBytes := 0
  stackSlots := 1
  code := [.bin (R .rsi) .add (rg .rbx) (im 1), .bin (R .rdx) .add (rg .rbx) (im 2),
           .bin (R .rcx) .add (rg .rbx) (im 3), .bin (R .r8) .add (rg .rbx) (im 4),
           .bin (R .r9) .add (rg .rbx) (im 5), .bin (.stack 0) .add (rg .rbx) (im 6),
           .bin (R .rax) .add (rg .rbx) (im 7),
           .call "c_sum8" [rg .rbx, rg .rsi, rg .rdx, rg .rcx, rg .r8, rg .r9, sl 0, rg .rax]
             [R .rdi],
           .bin (R .rax) .add (rg .rdi) (rg .rbx), .ret [rg .rax]]

/-- `mp_rotate(a, b, c) = c_triple(c, a, b)`, whose arguments are a cycle of the registers its
parameters arrive in. -/
def rotate : Fn (Loc Reg) where
  name := "mp_rotate"
  params := [R .rdi, R .rsi, R .rdx]
  results := 1
  dataBytes := 0
  stackSlots := 0
  code := [.call "c_triple" [rg .rdx, rg .rdi, rg .rsi] [R .rax], .ret [rg .rax]]

/-- `mp_memops(p, x)` writes `x` and two narrower stores to the data block, reads back the word,
stores its low four bytes at `p + 8`, and returns that word plus the low two bytes at `p`. -/
def memops : Fn (Loc Reg) where
  name := "mp_memops"
  params := [R .rdi, .stack 0]
  results := 1
  dataBytes := 24
  stackSlots := 1
  code := [.frameAddr (R .r8) 8, .store .w8 (rg .r8) 0 (sl 0), .store .w1 (rg .r8) 3 (im 0xAB),
           .store .w2 (rg .r8) 6 (im 0x1234), .load (R .rax) .w8 (rg .r8) 0,
           .frameAddr (.stack 0) 16, .store .w8 (sl 0) 0 (rg .rax), .load (.stack 0) .w8 (sl 0) 0,
           .store .w4 (rg .rdi) 8 (sl 0), .load (R .rcx) .w2 (rg .rdi) 0,
           .load (R .rdx) .w1 (rg .rdi) 1, .bin (R .rcx) .add (rg .rcx) (rg .rdx),
           .bin (R .rax) .add (rg .rax) (rg .rcx), .ret [rg .rax]]

/-- `mp_write(fd, buf, len)` makes the system call `write` and returns its result plus
`1000 * len`, with `len` in `rax` and the result in `rcx`, both registers the system call
pattern borrows. -/
def write : Fn (Loc Reg) where
  name := "mp_write"
  params := [R .rsi, R .rdx, R .rax]
  results := 1
  dataBytes := 0
  stackSlots := 0
  code := [.syscall [im 1, rg .rsi, rg .rdx, rg .rax] (R .rcx),
           .bin (R .rax) .mul (rg .rax) (im 1000), .bin (R .rax) .add (rg .rax) (rg .rcx),
           .ret [rg .rax]]

/-- `mp_compare(a, b)` packs the four comparisons into bits: `a == b`, `a != b`, `a < b`,
`a <= b`, and adds 16 when the conditional jumps find `a > b` and 32 when they find `a >= b`. -/
def compare : Fn (Loc Reg) where
  name := "mp_compare"
  params := [R .rdi, .stack 0]
  results := 1
  dataBytes := 0
  stackSlots := 1
  code := [.bin (R .rax) .eq (rg .rdi) (sl 0),
           .bin (R .rcx) .ne (rg .rdi) (sl 0), .bin (R .rcx) .shl (rg .rcx) (im 1),
           .bin (R .rax) .bor (rg .rax) (rg .rcx),
           .bin (R .rcx) .ult (rg .rdi) (sl 0), .bin (R .rcx) .shl (rg .rcx) (im 2),
           .bin (R .rax) .bor (rg .rax) (rg .rcx),
           .bin (R .rcx) .ule (rg .rdi) (sl 0), .bin (R .rcx) .shl (rg .rcx) (im 3),
           .bin (R .rax) .bor (rg .rax) (rg .rcx),
           .jcmp .ule (rg .rdi) (sl 0) 1, .bin (R .rax) .add (rg .rax) (im 16), .label 1,
           .jcmp .ult (sl 0) (rg .rdi) 2, .jcmp .eq (sl 0) (rg .rdi) 2, .jmp 3, .label 2,
           .bin (R .rax) .add (rg .rax) (im 32), .label 3, .ret [rg .rax]]

/-- `mp_loop(n)`, the sum of `i * i` for `i` below `n`, counting in a spill slot and testing
with `jnz`. -/
def loop : Fn (Loc Reg) where
  name := "mp_loop"
  params := [.stack 0]
  results := 1
  dataBytes := 0
  stackSlots := 2
  code := [.mov (.stack 1) (im 0), .mov (R .rax) (im 0), .label 0,
           .bin (R .rcx) .ult (sl 1) (sl 0), .jnz (rg .rcx) 1, .ret [rg .rax], .label 1,
           .bin (R .rdx) .mul (sl 1) (sl 1), .bin (R .rax) .add (rg .rax) (rg .rdx),
           .bin (.stack 1) .add (sl 1) (im 1), .tick 3, .jmp 0]

/-- `mp_imm(x) = ((x + 0xFFFFFFFF) ^ 0x8000000000000005) - (2^64 - 1) + (x - 0x80000000)`,
computed with immediates that do and do not fit a sign-extended 32-bit field. -/
def imm : Fn (Loc Reg) where
  name := "mp_imm"
  params := [R .rdi]
  results := 1
  dataBytes := 0
  stackSlots := 1
  code := [.bin (.stack 0) .add (rg .rdi) (im 0xFFFFFFFF),
           .bin (.stack 0) .bxor (sl 0) (im 0x8000000000000005),
           .bin (R .rax) .sub (sl 0) (im (2 ^ 64 - 1)),
           .bin (R .rdi) .sub (rg .rdi) (im (2 ^ 64 + 0x80000000)),
           .bin (R .rax) .add (rg .rax) (rg .rdi), .ret [rg .rax]]

/-- `mp_callsaved(a, b) = c_triple(a, b, a) + c_triple(b, a, b) * 2`, keeping `a`, `b` and the
first result in callee-saved registers, which the prologue therefore saves. -/
def callSaved : Fn (Loc Reg) where
  name := "mp_callsaved"
  params := [R .r12, R .r13]
  results := 1
  dataBytes := 0
  stackSlots := 0
  code := [.call "c_triple" [rg .r12, rg .r13, rg .r12] [R .r14],
           .call "c_triple" [rg .r13, rg .r12, rg .r13] [R .rax],
           .bin (R .rax) .add (rg .rax) (rg .rax), .bin (R .rax) .add (rg .rax) (rg .r14),
           .ret [rg .rax]]

/-- The sample module, which calls the C functions `c_sum8` and `c_triple`. -/
def sampleModule : Module (Loc Reg) where
  name := "select_samples"
  fns := [add3, divrem, shifts, sum8, call8, rotate, memops, write, compare, loop, imm, callSaved]
  externs := ["c_sum8", "c_triple"]

end Millipede.Tests.SelectSamples
