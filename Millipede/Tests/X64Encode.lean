module

public import Millipede.Target.X64.Decode
meta import Millipede.Target.X64.Decode
public import Millipede.Target.X64.Asm
meta import Millipede.Target.X64.Asm

/-!
# Tests of the x86-64 encoder, decoder and assembler

`samples` lists machine instructions over every register and over immediates and displacements
at the edges of each encoding form. The checks below decode the bytes of each one and compare
with the original, and `scripts/test-x64-encode.sh` disassembles the same bytes with `objdump`
and compares with `MachInstr.toIntel`. Changing an opcode, a REX bit or a field width in the
encoder makes the round trip here or the comparison there fail; the script shows this on a
seeded bug.
-/

@[expose] public section

namespace Millipede.X64.Tests

/-- Every register. -/
def allRegs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- Displacements at the edges of each form. -/
def sampleDisps : List Int := [0, 1, -1, 127, -128, 128, -129, 0x12345, -0x80000000, 0x7fffffff]

/-- Signed immediates at the edges of each form. -/
def sampleInts : List Int := [0, 1, -1, 100, 127, -128, 128, -129, 0x7fffffff, -0x80000000]

/-- Unsigned immediates of `mov` at the edges of each form. -/
def sampleNats : List Nat :=
  [0, 1, 0xffffffff, 0x100000000, 2 ^ 64 - 1, 2 ^ 64 - 2 ^ 31, 2 ^ 64 - 2 ^ 31 - 1, 2 ^ 63]

/-- Jump offsets at the edges of each form. -/
def sampleOffsets : List Int := [0, 2, -126, 129, 130, -127, 0x1000, -0x1000, 0x7fffffff]

/-- The sample instructions. -/
def samples : List MachInstr :=
  let aluOps : List AluOp := [.add, .sub, .and, .or, .xor, .cmp]
  let conds : List Cond := [.e, .ne, .b, .be, .a, .ae]
  let shifts : List ShiftOp := [.shl, .shr]
  let mems : List Mem := allRegs.flatMap fun base => sampleDisps.map fun disp => { base, disp }
  let memOps : List (Reg → Mem → Instr) :=
    [.load64, .load32, .load16, .load8, .lea, fun r m => .store64 m r, fun r m => .store32 m r,
     fun r m => .store16 m r, fun r m => .store8 m r]
  let plain : List Instr :=
    (allRegs.flatMap fun a => allRegs.flatMap fun b =>
      [.movRR a b, .imulRR a b, .testRR a b] ++ aluOps.map fun op => .aluRR op a b) ++
    (allRegs.flatMap fun r =>
      [.div r, .notR r, .push r, .pop r] ++ sampleNats.map (.movRI r) ++
      (aluOps.flatMap fun op => sampleInts.map (.aluRI op r)) ++
      (shifts.flatMap fun op => [.shiftCL op r, .shiftI op r 1, .shiftI op r 0, .shiftI op r 63]) ++
      conds.map fun c => .setcc c r) ++
    (memOps.flatMap fun op => [Reg.rax, .rsi, .rdi, .r9, .r12, .r15].flatMap fun r =>
      mems.map (op r)) ++
    [.ret, .syscall]
  plain.map .plain ++
    sampleOffsets.flatMap fun offset =>
      [.jmpRel offset, .callRel offset] ++ conds.map fun c => .jccRel c offset

/-- The samples whose decoded bytes do not give them back. -/
def roundTripFailures : List MachInstr :=
  samples.filter fun instr =>
    match encode instr with
    | some bytes => decode (bytes ++ [0x90, 0x90]) != some { instr, length := bytes.length }
    | none => true

#guard samples.length > 5000
#guard roundTripFailures = []

/-- A function with a forward jump that fits the short form only when a backward jump takes the
short form too, and a call. -/
def sampleFunction : List Instr :=
  [.push .rbp, .movRR .rbp .rsp, .label 0, .jcc .e 1] ++
    (List.replicate 31 (.load64 .rax { base := .rbp, disp := -8 })) ++
    [.jmp 0, .label 1, .call "callee", .pop .rbp, .ret]

#guard match assemble sampleFunction with
  | .ok out =>
    out.bytes.length = 4 + 2 + 31 * 4 + 2 + 5 + 2 &&
    out.relocs == [{ offset := 4 + 2 + 124 + 2 + 1, symbol := "callee", kind := .pc32,
                     addend := -4 }] &&
    out.labels == [{ label := 0, offset := 4 }, { label := 1, offset := 4 + 2 + 124 + 2 }]
  | .error _ => false

/-- A function whose forward and backward jumps are out of reach of the short form. -/
def longJumpFunction : List Instr :=
  [.label 0, .jcc .ne 1] ++ List.replicate 40 (.load64 .rax { base := .rbp, disp := -8 }) ++
    [.jmp 0, .label 1, .ret]

#guard match assemble longJumpFunction with
  | .ok out => out.bytes.take 2 == [0x0F, 0x85] && out.bytes.length = 6 + 160 + 5 + 1
  | .error _ => false

#guard (assemble [.jmp 3]).toOption.isNone
#guard (assemble [.label 1, .label 1]).toOption.isNone

end Millipede.X64.Tests
