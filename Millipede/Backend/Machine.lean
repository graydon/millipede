module

public import Millipede.Compile.Syscall
public import Millipede.Compile.CCall

/-!
# What a fixed-width machine runs against

The environment of a machine whose instructions are four bytes, and the fetch of an instruction's
bytes, which is stuck when the program counter is not a multiple of four or a byte is not
executable. A call to the address of one of the environment's C entries is one step of the machine.
-/

namespace Millipede.Backend

/-- What the machine runs against: executable regions, the entries of C functions, system calls
and oracle. This is data. -/
public structure MachEnv where
  /-- the regions from which instructions may be fetched -/
  code : List Region
  /-- the entries of the C functions the program calls -/
  cEntries : List CEntry
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- the oracle that answers extern calls -/
  oracle : Oracle

/-- The entry of a C function at `addr` that a call of it reaches, if any. -/
@[expose]
public def MachEnv.cEntryAt (env : MachEnv) (addr : Nat) (wordBits : Nat := 64) : Option CEntry :=
  env.cEntries.find? fun entry => entry.addr == (BitVec.ofNat wordBits addr).toNat

/-- The entry a call of an address reaches does not depend on the address's representation. -/
@[simp]
public theorem MachEnv.cEntryAt_ofNat (env : MachEnv) (addr : Nat) (wordBits : Nat := 64) :
    env.cEntryAt (BitVec.ofNat wordBits addr).toNat wordBits = env.cEntryAt addr wordBits := by
  simp [MachEnv.cEntryAt]

/-- The environment with the entries of C functions `entries` in place of its own. -/
@[expose]
public def MachEnv.withC (env : MachEnv) (entries : List CEntry) : MachEnv :=
  { env with cEntries := entries }

/-- The entry at an address below `2^wordBits` of an environment with `entries` is the first of
them at that address. -/
public theorem MachEnv.cEntryAt_withC (env : MachEnv) (entries : List CEntry) {addr : Nat}
    (wordBits : Nat := 64) (below : addr < 2 ^ wordBits) :
    (env.withC entries).cEntryAt addr wordBits = entries.find? (·.addr == addr) := by
  simp [cEntryAt, withC, Nat.mod_eq_of_lt below]

/-- An address below `2^wordBits` that no entry is at has no entry. -/
public theorem MachEnv.cEntryAt_withC_none (env : MachEnv) {entries : List CEntry} {addr : Nat}
    (wordBits : Nat := 64) (below : addr < 2 ^ wordBits)
    (absent : ∀ entry ∈ entries, entry.addr ≠ addr) :
    (env.withC entries).cEntryAt addr wordBits = none := by
  rw [cEntryAt_withC env entries wordBits below]
  exact List.find?_eq_none.mpr fun entry member same => absent entry member (by simpa using same)

/-- Evidence that `entry` is the sole entry at its address in `entries` and that its address fits
in `wordBits` bits. This is proof-only evidence. -/
public structure CEntryUnique (entries : List CEntry) (entry : CEntry) (wordBits : Nat := 64) :
    Prop where
  /-- `entry` belongs to `entries` -/
  member : entry ∈ entries
  /-- no other entry in `entries` shares `entry`'s address -/
  alone : ∀ other ∈ entries, other.addr = entry.addr → other = entry
  /-- `entry`'s address fits in `wordBits` bits -/
  below : entry.addr < 2 ^ wordBits

/-- An entry alone at its address below `2^wordBits` is the entry there. -/
public theorem MachEnv.cEntryAt_withC_alone (env : MachEnv) {entries : List CEntry} {entry : CEntry}
    (wordBits : Nat := 64) (unique : CEntryUnique entries entry wordBits) :
    (env.withC entries).cEntryAt entry.addr wordBits = some entry := by
  rw [cEntryAt_withC env entries wordBits unique.below]
  cases found : entries.find? (·.addr == entry.addr) with
  | none => exact absurd (List.find?_eq_none.mp found entry unique.member) (by simp)
  | some other =>
    rw [unique.alone other (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found)]

/-- Whether every byte of `[addr, addr + count)` lies in an executable region. -/
@[expose]
public def MachEnv.executable (env : MachEnv) (addr count : Nat) : Bool :=
  (List.range count).all fun i => env.code.any fun region => region.contains (addr + i)

/-- The four bytes at `pc`, when `pc` is a multiple of four and they are executable. -/
@[expose]
public def MachEnv.fetchBytes (env : MachEnv) (mem : Memory) {wordBits : Nat}
    (pc : BitVec wordBits) : Option (List UInt8) :=
  if pc.toNat % 4 != 0 || !env.executable pc.toNat 4 then none else some (mem.readBytes pc.toNat 4)

end Millipede.Backend
