module

public import Millipede.Target.RV32.Instr
public import Millipede.Target.RV64.Encode

@[expose] public section

/-!
# The RV32 encoder

An RV32 instruction has the word of its RV64 counterpart `toRV64`, so the encoder is the RV64
encoder. A 5-bit shift amount fills the low five bits of the 6-bit RV64 field and leaves bit 25
clear, which is the RV32 encoding. `scripts/targets/rv32-encode-check.sh` checks the words against
`llvm-mc` and `llvm-objdump` for `riscv32`.
-/

namespace Millipede.RV32

/-- The instruction word of an instruction as a number. -/
def encN (i : Instr) : Nat := RV64.encN i.toRV64

/-- The instruction word of an instruction. -/
def encode (i : Instr) : BitVec 32 := RV64.encode i.toRV64

/-- The four bytes of an instruction, little-endian. -/
def bytes (i : Instr) : List UInt8 := RV64.bytes i.toRV64

@[simp] theorem bytes_length (i : Instr) : (bytes i).length = 4 := RV64.bytes_length _

end Millipede.RV32
