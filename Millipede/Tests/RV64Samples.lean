module

public import Millipede.Target.RV64.Decode
meta import Millipede.Target.RV64.Decode

/-!
# RISC-V 64 instructions for the encoder test

The machine instructions `scripts/test-rv64.sh` encodes and checks against an external assembler,
each with the text the assembler reads for it. The samples cover every form of the subset, every
register in each register field, immediates and offsets at both ends of their range, and jumps
and branches at the ends of their reach. The guards check that every sample encodes and that the
decoder reads it back.
-/

@[expose] public section

namespace Millipede.Tests.RV64Samples

open Millipede.RV64

/-- The assembler's names of the registers, in the order of their numbers. -/
def regNames : List String :=
  ["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
   "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
   "t5", "t6"]

/-- The assembler's name of a register. -/
def regName (reg : Reg) : String := regNames.getD reg.num "?"

/-- The assembler's mnemonic of a register operation. -/
def opName : RegOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor" | .sll => "sll"
  | .srl => "srl" | .sltu => "sltu" | .mul => "mul" | .mulhu => "mulhu" | .divu => "divu"
  | .remu => "remu" | .sra => "sra" | .slt => "slt" | .div => "div" | .rem => "rem"

/-- The assembler's mnemonic of an immediate operation. -/
def immOpName : ImmOp → String
  | .addi => "addi" | .xori => "xori" | .sltiu => "sltiu"

/-- The assembler's mnemonic of a load of a width. -/
def loadName : Flat.Width → String
  | .w1 => "lbu" | .w2 => "lhu" | .w4 => "lwu" | .w8 => "ld"

/-- The assembler's mnemonic of a store of a width. -/
def storeName : Flat.Width → String
  | .w1 => "sb" | .w2 => "sh" | .w4 => "sw" | .w8 => "sd"

/-- The assembler's mnemonic of a branch. -/
def condName : Cond → String
  | .eq => "beq" | .ne => "bne" | .ltu => "bltu" | .geu => "bgeu"

/-- A signed offset from the current instruction, as the assembler reads it. -/
def dotOffset (offset : Int) : String :=
  if offset < 0 then s!".-{offset.natAbs}" else s!".+{offset.toNat}"

/-- The assembler's text of a machine instruction. `lui` takes its immediate as the unsigned
20-bit field. -/
def asmText : MachInstr → String
  | .plain (.reg op dst lhs rhs) => s!"{opName op} {regName dst}, {regName lhs}, {regName rhs}"
  | .plain (.imm op dst src imm) => s!"{immOpName op} {regName dst}, {regName src}, {imm}"
  | .plain (.slli dst src shamt) => s!"slli {regName dst}, {regName src}, {shamt}"
  | .plain (.lui dst imm) => s!"lui {regName dst}, {(imm % 2 ^ 20).toNat}"
  | .plain (.load width dst base offset) =>
    s!"{loadName width} {regName dst}, {offset}({regName base})"
  | .plain (.store width src base offset) =>
    s!"{storeName width} {regName src}, {offset}({regName base})"
  | .plain .ret => "ret"
  | .plain .ecall => "ecall"
  | .plain (.label _) | .plain (.j _) | .plain (.branch _ _ _ _) | .plain (.call _) =>
    "unencodable"
  | .jalRel rd offset => s!"jal {regName rd}, {dotOffset offset}"
  | .branchRel cond lhs rhs offset =>
    s!"{condName cond} {regName lhs}, {regName rhs}, {dotOffset offset}"

/-- Every register, in the order of its number. -/
def regs : List Reg := (List.range 32).map Reg.ofNum

/-- The register operations. -/
def regOps : List RegOp :=
  [.add, .sub, .and, .or, .xor, .sll, .srl, .sltu, .mul, .mulhu, .divu, .remu, .sra, .slt, .div,
   .rem]

/-- The immediate operations. -/
def immOps : List ImmOp := [.addi, .xori, .sltiu]

/-- The branch conditions. -/
def conds : List Cond := [.eq, .ne, .ltu, .geu]

/-- The access widths. -/
def widths : List Flat.Width := [.w1, .w2, .w4, .w8]

/-- The register `k` places after `reg`, so the fields of one sample hold different registers. -/
def regAfter (reg : Reg) (k : Nat) : Reg := Reg.ofNum ((reg.num + k) % 32)

/-- The samples. -/
def samples : List MachInstr :=
  -- every register in each register field of every register operation
  (regOps.flatMap fun op => regs.map fun reg =>
    .plain (.reg op reg (regAfter reg 7) (regAfter reg 13))) ++
  -- immediates at both ends of their range
  (immOps.flatMap fun op => [-2048, -1, 0, 1, 2047].map fun imm =>
    .plain (.imm op (regAfter .a0 (imm.natAbs % 32)) .s11 imm)) ++
  (regs.map fun reg => .plain (.imm .addi reg (regAfter reg 3) 5)) ++
  [.plain (.slli .a0 .a1 0), .plain (.slli .t6 .s0 63), .plain (.slli .ra .zero 12),
   .plain (.lui .a0 0), .plain (.lui .t6 (2 ^ 19 - 1)), .plain (.lui .s3 (-(2 ^ 19))),
   .plain (.lui .sp (-1)), .plain .ret, .plain .ecall] ++
  -- every width at both ends of its offset, from `sp` and from another register
  (widths.flatMap fun width => [Reg.sp, .t4].flatMap fun base =>
    [-2048, 0, 8, 2047].flatMap fun offset =>
      [.plain (.load width .a1 base offset), .plain (.store width .s1 base offset)]) ++
  -- jumps and branches at the ends of their reach
  [.jalRel .zero 0, .jalRel .zero 4, .jalRel .zero (-4), .jalRel .ra (2 ^ 20 - 2),
   .jalRel .ra (-(2 ^ 20)), .jalRel .zero 0x12346, .jalRel .ra (-0x5678a)] ++
  (conds.flatMap fun cond =>
    [.branchRel cond .a0 .a1 8, .branchRel cond .t6 .zero (2 ^ 12 - 2),
     .branchRel cond .s0 .ra (-(2 ^ 12)), .branchRel cond .a5 .s7 (-0x2aa)])

/-- Whether a sample encodes and its word decodes back to it. -/
def roundTrips (instr : MachInstr) : Bool :=
  match encode instr with
  | some word => decodeWord word == some instr
  | none => false

#guard samples.length > 450
#guard samples.all roundTrips

-- the encoder refuses what it cannot encode
#guard encode (.plain (.imm .addi .a0 .a1 2048)) = none
#guard encode (.plain (.slli .a0 .a1 64)) = none
#guard encode (.plain (.lui .a0 (2 ^ 19))) = none
#guard encode (.plain (.load .w8 .a0 .a1 (-2049))) = none
#guard encode (.jalRel .ra 3) = none
#guard encode (.jalRel .ra (2 ^ 20)) = none
#guard encode (.branchRel .eq .a0 .a1 (2 ^ 12)) = none

-- words the decoder must refuse: `srai a0, a0, 1`, `lw a0, 0(a0)` and a compressed `c.nop`
#guard decodeWord 0x40155513 = none
#guard decodeWord 0x00052503 = none
#guard decodeWord 0x00000001 = none

end Millipede.Tests.RV64Samples
