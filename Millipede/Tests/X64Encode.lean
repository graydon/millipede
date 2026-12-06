module

public import Millipede.Target.X64.Decode
meta import Millipede.Target.X64.Decode
public import Millipede.Tests.X64Samples
meta import Millipede.Tests.X64Samples
public import Millipede.Target.X64.Asm
meta import Millipede.Target.X64.Asm

/-!
# Tests of the x86-64 encoder, decoder and assembler

The checks below decode the bytes of each instruction of `samples` and compare with the
original, and check the layout of jumps and the relocations of calls in assembled functions.
Changing the width of a field read by the decoder, such as the displacement of a `jcc`, makes
`roundTripFailures` non-empty.
-/

@[expose] public section

namespace Millipede.X64.Tests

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

#guard match assemble [.ret, .leaSym .r9 "table" 16] with
  | .ok out =>
    out.bytes == [0xC3, 0x4C, 0x8D, 0x0D, 0, 0, 0, 0] &&
    out.relocs == [{ offset := 4, symbol := "table", kind := .pc32, addend := 12 }]
  | .error _ => false

#guard (assemble [.jmp 3]).toOption.isNone
#guard (assemble [.label 1, .label 1]).toOption.isNone

end Millipede.X64.Tests
