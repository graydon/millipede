module

public import Millipede.Compile.Syscall

/-!
# Linux system calls on a register machine

The model of a Linux system call made at a target's trap instruction, for a kernel that takes
the number in one register and the arguments in others. The call reads and writes memory as the
shared `SyscallSpec` says, the oracle answers it, and the kernel keeps every other register.

Every level down to Lin names a system call by its x86-64 number. AArch64 and RISC-V number their
calls by the kernel's generic table, `genericNumber`, and their models record the event under the
x86-64 number, which `genericCanonical` gives back.
-/

namespace Millipede.Backend

/-- Pairs `(x86_64Number, genericNumber)` for every Linux system call Millipede models. -/
@[expose]
public def linuxGenericTable : List (Nat × Nat) :=
  [(0, 63), (1, 64), (3, 57), (8, 62), (17, 67), (18, 68), (41, 198), (42, 203), (44, 206),
    (49, 200), (50, 201), (60, 93), (112, 157), (217, 61), (231, 94), (292, 24), (318, 278)]

/-- The number of a system call in the kernel's generic table, which AArch64 and RISC-V Linux
use, for a call named by its x86-64 number. -/
@[expose]
public def genericNumber (x64 : Nat) : Option Nat :=
  (linuxGenericTable.find? (·.1 == x64)).map (·.2)

/-- The x86-64 number of a system call of the kernel's generic table, which names it in an event. -/
@[expose]
public def genericCanonical (generic : Nat) : Option Nat :=
  (linuxGenericTable.find? (·.2 == generic)).map (·.1)

/-- Every generic system call number that `genericCanonical` maps back fits in 32 bits. -/
public theorem genericCanonical_lt {native number : Nat}
    (h : genericCanonical native = some number) : native < 2 ^ 32 := by
  simp only [genericCanonical, Option.map_eq_some_iff] at h
  obtain ⟨entry, hfind, rfl⟩ := h
  cases entry with
  | mk x g =>
    have hmem := List.mem_of_find?_eq_some hfind
    have heq : g = native := by simpa using List.find?_some hfind
    subst heq
    simp only [linuxGenericTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    omega

/-- The generic number of a modelled system call maps back to the x86-64 number, which fits in
32 bits. -/
public theorem genericNumber_canonical {number native : Nat}
    (h : genericNumber number = some native) :
    genericCanonical native = some number ∧ number < 2 ^ 32 := by
  simp only [genericNumber, Option.map_eq_some_iff] at h
  obtain ⟨entry, hfind, rfl⟩ := h
  cases entry with
  | mk x g =>
    have hmem := List.mem_of_find?_eq_some hfind
    have heq : x = number := by simpa using List.find?_some hfind
    subst heq
    simp only [linuxGenericTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide

/-- How a target's kernel takes a system call: its number and argument registers and the x86-64
number of each of its numbers. This is data, one value per target. -/
public structure SyscallAbi (R : Type) where
  /-- the register that holds the number -/
  numberReg : R
  /-- the registers that hold the arguments, in order -/
  argRegs : List R
  /-- the x86-64 number of a call of this kernel's numbering -/
  canonical : Nat → Option Nat

/-- The machine as a system call sees it: registers, memory and world. This is data. -/
public structure SyscallMachine (R : Type) (wordBits : Nat := 64) where
  /-- each register's value, or `none` when it is undefined -/
  regs : R → Option (BitVec wordBits)
  /-- the memory -/
  mem : Memory
  /-- the events so far -/
  world : World

/-- What a system call leaves behind on the machine: the result word for the result register,
the memory and the world after it, and the exit status when it ends the process. This is data. -/
public structure SyscallEffect (wordBits : Nat := 64) where
  /-- the result word -/
  result : BitVec wordBits
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call -/
  world : World
  /-- the exit status, when the call ends the process -/
  exitStatus : Option Nat

/-- Make the system call `number`, by its x86-64 Linux number, with its argument words in the
registers `argRegs` of `machine`, in order, or `none` when the number is not modelled, a register
it reads is undefined or a buffer is not accessible. Linux takes it at the trap instruction, and
macOS and Windows at the entry of a function of the system's library or the program's runtime. -/
@[expose]
public def performService {R : Type} {wordBits : Nat} (spec : SyscallSpec) (oracle : Oracle)
    (machine : SyscallMachine R wordBits) (argRegs : List R) (number : Nat) :
    Option (SyscallEffect wordBits) := do
  let arity ← linuxSyscallArity number
  let args ← (argRegs.take arity).mapM machine.regs
  let outcome ← spec.perform oracle machine.world machine.mem (BitVec.ofNat wordBits number :: args)
  let result ← outcome.results.head?
  let exitStatus : Option Nat :=
    if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none
  return { result, mem := outcome.mem, world := outcome.world, exitStatus }

/-- Make the Linux system call whose number and arguments the registers of `machine` hold, or `none`
when the number is not modelled, a register it reads is undefined or a buffer is not accessible. -/
@[expose]
public def SyscallAbi.perform {R : Type} {wordBits : Nat} (abi : SyscallAbi R) (spec : SyscallSpec)
    (oracle : Oracle) (machine : SyscallMachine R wordBits) : Option (SyscallEffect wordBits) := do
  performService spec oracle machine abi.argRegs
      (← abi.canonical (← machine.regs abi.numberReg).toNat)

end Millipede.Backend
