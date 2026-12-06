module

public import Millipede.Compile.Syscall

/-!
# What a fixed-width machine runs against

The environment of a machine model whose instructions are four bytes, written once for AArch64
and RISC-V: the executable regions, the system-call model and the oracle, and the fetch of an
instruction's bytes, which is stuck when the program counter is not a multiple of four or a byte
is not executable.
-/

@[expose] public section

namespace Millipede.Backend

/-- What the machine runs against: the executable regions, the system-call model and the oracle.
This is data, fixed for a whole run. -/
structure MachEnv where
  /-- the regions from which instructions may be fetched -/
  code : List Region
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- the oracle that answers extern calls -/
  oracle : Oracle

/-- Whether every byte of `[addr, addr + count)` lies in an executable region. -/
def MachEnv.executable (env : MachEnv) (addr count : Nat) : Bool :=
  (List.range count).all fun i => env.code.any fun region => region.contains (addr + i)

/-- The four bytes of the instruction at `pc`, when `pc` is a multiple of four and they are
executable. -/
def MachEnv.fetchBytes (env : MachEnv) (mem : Memory) (pc : BitVec 64) : Option (List UInt8) :=
  if pc.toNat % 4 != 0 || !env.executable pc.toNat 4 then none else some (mem.readBytes pc.toNat 4)

end Millipede.Backend
