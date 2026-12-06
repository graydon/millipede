module

public import Millipede.Object.Loader
public import Millipede.Target.X64.Sem

/-!
# Starting the x86-64 machine

The x86-64 machine starts from the state the loader model gives: `rip` at the entry, `rsp` at
the top of the stack region, the memory of the loaded segments and the stack, and no events yet.
Every other register and every flag is undefined, which is weaker than the kernel, which clears
them, so a program proved not to get stuck from this state never reads one before writing it.
Instructions are fetched only from the segments the program headers mark executable.
-/

@[expose] public section

namespace Millipede.Loader

/-- The machine state a loaded program starts in. -/
def initialState (loaded : Loaded) : X64.MachState :=
  { regs := fun reg => if reg = .rsp then some (BitVec.ofNat 64 loaded.stackPointer) else none,
    rip := BitVec.ofNat 64 loaded.entry, flags := X64.Flags.undefined, mem := loaded.memory,
    world := [] }

/-- What a loaded program runs against: its executable segments, the entries of the C functions
it calls, the system-call model and the oracle. -/
def machEnv (loaded : Loaded) (cEntries : List X64.CEntry) (syscalls : SyscallSpec)
    (oracle : Oracle) : X64.MachEnv :=
  { code := loaded.executableRegions, cEntries := cEntries, syscalls := syscalls,
    oracle := oracle }

end Millipede.Loader
