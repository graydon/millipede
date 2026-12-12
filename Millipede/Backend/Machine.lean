module

public import Millipede.Compile.Syscall
public import Millipede.Compile.CCall

/-!
# What a fixed-width machine runs against

The environment of a machine whose instructions are four bytes, and the fetch of an instruction's
bytes, which is stuck when the program counter is not a multiple of four or a byte is not
executable. A call to the address of one of the environment's C entries is one step of the machine.
-/

@[expose] public section

namespace Millipede.Backend

/-- What the machine runs against: executable regions, the entries of C functions, system calls
and oracle. This is data. -/
structure MachEnv where
  /-- the regions from which instructions may be fetched -/
  code : List Region
  /-- the entries of the C functions the program calls -/
  cEntries : List CEntry
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- the oracle that answers extern calls -/
  oracle : Oracle

/-- The entry of a C function at `addr` that a call of it reaches, if any. The standard conventions
of the fixed-width targets, AAPCS64 and the RISC-V psABI, do not return the hidden result pointer
that the word convention of `CEntry` returns, so a function with a hidden result is no entry: a
call of its address is a call of ordinary code. -/
def MachEnv.cEntryAt (env : MachEnv) (addr : Nat) : Option CEntry :=
  env.cEntries.find? fun entry => entry.addr == (BitVec.ofNat 64 addr).toNat && !entry.hiddenResult

/-- The entry a call of an address reaches does not depend on the address's representation. -/
@[simp] theorem MachEnv.cEntryAt_ofNat (env : MachEnv) (addr : Nat) :
    env.cEntryAt (BitVec.ofNat 64 addr).toNat = env.cEntryAt addr := by
  simp [MachEnv.cEntryAt]

/-- Whether every byte of `[addr, addr + count)` lies in an executable region. -/
def MachEnv.executable (env : MachEnv) (addr count : Nat) : Bool :=
  (List.range count).all fun i => env.code.any fun region => region.contains (addr + i)

/-- The four bytes at `pc`, when `pc` is a multiple of four and they are executable. -/
def MachEnv.fetchBytes (env : MachEnv) (mem : Memory) (pc : BitVec 64) : Option (List UInt8) :=
  if pc.toNat % 4 != 0 || !env.executable pc.toNat 4 then none else some (mem.readBytes pc.toNat 4)

end Millipede.Backend
