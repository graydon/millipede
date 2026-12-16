module

public import Millipede.Target.A64.Decode
meta import Millipede.Target.A64.Decode

/-!
# AArch64 instructions for the encoder test

The machine instructions `scripts/test-a64.sh` encodes and checks against the GNU assembler, each
with the text the assembler reads for it. The samples cover every form of the subset, registers
at both ends of their range, `sp` where a form reads register 31 as it, every condition, every
load and store width at the largest offset it can encode, and branches at the ends of their
reach. The guards check that every sample encodes and that the decoder reads it back.
-/

@[expose] public section

namespace Millipede.Tests.A64Samples

open Millipede.A64

/-- The assembler's name of a register as a 64-bit operand. -/
def regX (reg : Reg) : String := if reg = .sp then "sp" else s!"x{reg.num}"

/-- The assembler's name of a register as a 32-bit operand. -/
def regW (reg : Reg) : String := if reg = .sp then "wsp" else s!"w{reg.num}"

/-- The assembler's name of a condition. -/
def condGnu : Cond → String
  | .eq => "eq" | .ne => "ne" | .hs => "hs" | .lo => "lo" | .hi => "hi" | .ls => "ls"
  | .ge => "ge" | .lt => "lt" | .gt => "gt" | .le => "le"

/-- The assembler's mnemonic of a register operation. -/
def opGnu : RegOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .orr => "orr" | .eor => "eor" | .mul => "mul"
  | .umulh => "umulh" | .udiv => "udiv" | .sdiv => "sdiv" | .lslv => "lslv" | .lsrv => "lsrv"
  | .asrv => "asrv"

/-- The suffix and register name of a load or store of a width. -/
def widthGnu (width : Flat.Width) (reg : Reg) : String × String :=
  match width with
  | .w1 => ("b", regW reg) | .w2 => ("h", regW reg) | .w4 => ("", regW reg) | .w8 => ("", regX reg)

/-- The shift of a register-offset access: the log2 of the width when scaled, else none. -/
def shiftGnu (width : Flat.Width) (scaled : Bool) : String :=
  if scaled then s!", lsl #{width.bytes.log2}" else ""

/-- A signed offset from the current instruction, as the assembler reads it. -/
def dotOffset (offset : Int) : String :=
  if offset < 0 then s!".-{offset.natAbs}" else s!".+{offset.toNat}"

/-- The assembler's text of a machine instruction. -/
def gnu : MachInstr → String
  | .plain (.reg op dst lhs rhs) => s!"{opGnu op} {regX dst}, {regX lhs}, {regX rhs}"
  | .plain (.mvn dst src) => s!"mvn {regX dst}, {regX src}"
  | .plain (.msub dst lhs rhs acc) => s!"msub {regX dst}, {regX lhs}, {regX rhs}, {regX acc}"
  | .plain (.addImm dst src imm) => s!"add {regX dst}, {regX src}, #{imm}"
  | .plain (.subImm dst src imm) => s!"sub {regX dst}, {regX src}, #{imm}"
  | .plain (.cmp lhs rhs) => s!"cmp {regX lhs}, {regX rhs}"
  | .plain (.cmpImm lhs imm) => s!"cmp {regX lhs}, #{imm}"
  | .plain (.movz dst imm shift) => s!"movz {regX dst}, #{imm}, lsl #{16 * shift}"
  | .plain (.movk dst imm shift) => s!"movk {regX dst}, #{imm}, lsl #{16 * shift}"
  | .plain (.cset dst cond) => s!"cset {regX dst}, {condGnu cond}"
  | .plain (.ldr width dst base offset) =>
    let (suffix, reg) := widthGnu width dst
    s!"ldr{suffix} {reg}, [{regX base}, #{offset}]"
  | .plain (.str width src base offset) =>
    let (suffix, reg) := widthGnu width src
    s!"str{suffix} {reg}, [{regX base}, #{offset}]"
  | .plain (.ldrIdx width dst base index scaled) =>
    let (suffix, reg) := widthGnu width dst
    s!"ldr{suffix} {reg}, [{regX base}, {regX index}{shiftGnu width scaled}]"
  | .plain (.strIdx width src base index scaled) =>
    let (suffix, reg) := widthGnu width src
    s!"str{suffix} {reg}, [{regX base}, {regX index}{shiftGnu width scaled}]"
  | .plain .ret => "ret"
  | .plain .svc => "svc #0"
  | .plain (.label _) | .plain (.b _) | .plain (.bcond _ _) | .plain (.bl _) => "unencodable"
  | .bRel offset => s!"b {dotOffset offset}"
  | .bcondRel cond offset => s!"b.{condGnu cond} {dotOffset offset}"
  | .blRel offset => s!"bl {dotOffset offset}"

/-- Every register but `sp`. -/
def gpRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The register operations. -/
def regOps : List RegOp :=
  [.add, .sub, .and, .orr, .eor, .mul, .umulh, .udiv, .sdiv, .lslv, .lsrv, .asrv]

/-- The conditions. -/
def conds : List Cond := [.eq, .ne, .hs, .lo, .hi, .ls, .ge, .lt, .gt, .le]

/-- The access widths. -/
def widths : List Flat.Width := [.w1, .w2, .w4, .w8]

/-- The samples. -/
def samples : List MachInstr :=
  -- every register in each register field of every register operation
  (regOps.flatMap fun op => gpRegs.zipIdx.map fun (reg, i) =>
    .plain (.reg op reg (gpRegs.getD ((i + 7) % 31) .x0) (gpRegs.getD ((i + 13) % 31) .x0))) ++
  (gpRegs.map fun reg => .plain (.mvn reg (gpRegs.getD ((reg.num + 5) % 31) .x0))) ++
  [.plain (.msub .x0 .x1 .x2 .x3), .plain (.msub .x30 .x29 .x28 .x27),
   .plain (.addImm .x29 .sp 0), .plain (.addImm .sp .sp 4080), .plain (.subImm .sp .sp 16),
   .plain (.addImm .x0 .x1 4095), .plain (.subImm .x30 .x16 1), .plain (.cmp .x1 .x2),
   .plain (.cmp .x30 .x0), .plain (.cmpImm .x3 4095), .plain (.cmpImm .sp 0),
   .plain (.cmpImm .x17 0), .plain (.movz .x0 0xffff 3), .plain (.movz .x30 0 0),
   .plain (.movk .x17 0x1234 1), .plain (.movk .x8 0xabcd 2), .plain .ret, .plain .svc] ++
  (conds.flatMap fun cond => [.plain (.cset .x0 cond), .plain (.cset .x30 cond)]) ++
  -- every width at offset zero and at the largest offset it can encode, from `sp` and a register
  (widths.flatMap fun width => [.sp, .x30].flatMap fun base =>
    [0, 4095 * width.bytes].flatMap fun offset =>
      [.plain (.ldr width .x1 base offset), .plain (.str width .x30 base offset)]) ++
  -- every width with a register offset, scaled or not, from `sp` and a register
  (widths.flatMap fun width => [.sp, .x30].flatMap fun base => [false, true].flatMap fun scaled =>
    [.plain (.ldrIdx width .x1 base .x30 scaled), .plain (.strIdx width .x30 base .x0 scaled)]) ++
  -- branches at the ends of their reach
  [.bRel 0, .bRel 4, .bRel (-4), .bRel (2 ^ 27 - 4), .bRel (-(2 ^ 27)), .blRel 0, .blRel 128,
   .blRel (-(2 ^ 27))] ++
  (conds.flatMap fun cond =>
    [.bcondRel cond 8, .bcondRel cond (2 ^ 20 - 4), .bcondRel cond (-(2 ^ 20))])

/-- Whether a sample encodes and its word decodes back to it. -/
def roundTrips (instr : MachInstr) : Bool :=
  match encode instr with
  | some word => decodeWord word == some instr
  | none => false

#guard samples.length > 350
#guard samples.all roundTrips

-- the encoder refuses what it cannot encode
#guard encode (.plain (.reg .add .sp .x0 .x1)) = none
#guard encode (.plain (.addImm .x0 .x1 4096)) = none
#guard encode (.plain (.ldr .w8 .x0 .x1 4)) = none
#guard encode (.plain (.ldrIdx .w8 .x0 .x1 .sp true)) = none
#guard encode (.bRel 2) = none
#guard encode (.bcondRel .eq (2 ^ 20)) = none

-- words the decoder must refuse: `add x0, x1, x2, lsl #1` and `b.al`
#guard decodeWord 0x8B020420 = none
#guard decodeWord 0x5400000E = none

end Millipede.Tests.A64Samples
