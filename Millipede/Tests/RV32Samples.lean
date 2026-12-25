module

public import Millipede.Target.RV32.Decode
public import Millipede.Tests.RVSamplesCommon
meta import Millipede.Target.RV32.Decode
meta import Millipede.Tests.RVSamplesCommon

/-!
# RISC-V 32 instructions for the encoder test

The machine instructions cover every form of the RV32IM subset, every register in each register
field, immediates and offsets at both ends of their range, and jumps and branches at the ends of
their reach. The guards check that every sample encodes and that the decoder reads it back, and
that out-of-range or unsupported encodings are refused.
-/

namespace Millipede.Tests.RV32Samples

open Millipede.RV32

/-- The assembler's mnemonic of a load of a width. -/
@[expose] public def loadName : MemWidth → String
  | .w1 => "lbu" | .w2 => "lhu" | .w4 => "lw"

/-- The assembler's mnemonic of a store of a width. -/
@[expose] public def storeName : MemWidth → String
  | .w1 => "sb" | .w2 => "sh" | .w4 => "sw"

/-- The assembler's text of a machine instruction. `lui` takes its immediate as the unsigned
20-bit field. -/
@[expose] public def asmText : MachInstr → String :=
  RVSamplesCommon.asmTextWith loadName storeName

/-- The access widths. -/
@[expose] public def widths : List MemWidth := [.w1, .w2, .w4]

/-- The samples. -/
@[expose] public def samples : List MachInstr :=
  RVSamplesCommon.samplesWith widths 31 4

/-- Whether a sample encodes and its word decodes back to it. -/
@[expose] public def roundTrips (instr : MachInstr) : Bool :=
  RVSamplesCommon.roundTripsWith encode decodeWord instr

#guard samples.length > 450
#guard samples.all roundTrips

-- the encoder refuses what it cannot encode
#guard encode (.plain (.imm .addi .a0 .a1 2048)) = none
#guard encode (.plain (.slli .a0 .a1 32)) = none
#guard encode (.plain (.lui .a0 (2 ^ 19))) = none
#guard encode (.plain (.load .w4 .a0 .a1 (-2049))) = none
#guard encode (.jalRel .ra 3) = none
#guard encode (.jalRel .ra (2 ^ 20)) = none
#guard encode (.branchRel .eq .a0 .a1 (2 ^ 12)) = none

-- words the decoder must refuse: `srai a0, a0, 1`, `lwu a0, 0(a0)`, `ld a0, 0(a0)` and a compressed `c.nop`
#guard decodeWord 0x40155513 = none
#guard decodeWord 0x00056503 = none
#guard decodeWord 0x00053503 = none
#guard decodeWord 0x00000001 = none

end Millipede.Tests.RV32Samples
