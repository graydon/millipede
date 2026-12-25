module

public import Millipede.Target.RV64.Decode
public import Millipede.Tests.RVSamplesCommon
meta import Millipede.Target.RV64.Decode
meta import Millipede.Tests.RVSamplesCommon

/-!
# RISC-V 64 instructions for the encoder test

The machine instructions `scripts/test-rv64.sh` encodes and checks against an external assembler,
each with the text the assembler reads for it. The samples cover every form of the subset, every
register in each register field, immediates and offsets at both ends of their range, and jumps
and branches at the ends of their reach. The guards check that every sample encodes and that the
decoder reads it back.
-/

namespace Millipede.Tests.RV64Samples

open Millipede.RV64

/-- The assembler's mnemonic of a load of a width. -/
@[expose] public def loadName : Flat.Width → String
  | .w1 => "lbu" | .w2 => "lhu" | .w4 => "lwu" | .w8 => "ld"

/-- The assembler's mnemonic of a store of a width. -/
@[expose] public def storeName : Flat.Width → String
  | .w1 => "sb" | .w2 => "sh" | .w4 => "sw" | .w8 => "sd"

/-- The assembler's text of a machine instruction. `lui` takes its immediate as the unsigned
20-bit field. -/
@[expose] public def asmText : MachInstr → String :=
  RVSamplesCommon.asmTextWith loadName storeName

/-- The access widths. -/
@[expose] public def widths : List Flat.Width := [.w1, .w2, .w4, .w8]

/-- The samples. -/
@[expose] public def samples : List MachInstr :=
  RVSamplesCommon.samplesWith widths 63 8

/-- Whether a sample encodes and its word decodes back to it. -/
@[expose] public def roundTrips (instr : MachInstr) : Bool :=
  RVSamplesCommon.roundTripsWith encode decodeWord instr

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
