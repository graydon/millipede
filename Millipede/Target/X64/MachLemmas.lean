module

public import Millipede.Target.X64.Sem
public import Millipede.Backend.SelMem

/-!
# Loads and stores in the x86-64 machine model

Lemmas about the x86-64 machine state that the proofs of selection and of the reactor share: the
state a store leaves, `MachState.stored`, and what a load reads after it,
`MachState.loadAt_stored_same8` and `MachState.loadAt_stored_apart`. The lemmas about memory alone
are those of `Backend.SelMem`, restated here under the names the reactor uses.
-/

@[expose] public section
namespace Millipede

namespace Memory

@[simp] theorem writeBytes_regions (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).regions = mem.regions := rfl

@[simp] theorem writeNat_regions (mem : Memory) (addr count value : Nat) :
    (mem.writeNat addr count value).regions = mem.regions := rfl

@[simp] theorem readable_writeNat (mem : Memory) (addr count value at_ size : Nat) :
    (mem.writeNat addr count value).readable at_ size = mem.readable at_ size := rfl

@[simp] theorem writable_writeNat (mem : Memory) (addr count value at_ size : Nat) :
    (mem.writeNat addr count value).writable at_ size = mem.writable at_ size := rfl

/-- The byte a write of a number leaves at an address: byte `a - addr` of the number inside the
written range, and the old byte outside it. -/
theorem writeNat_bytes (mem : Memory) (addr count value a : Nat) :
    (mem.writeNat addr count value).bytes a =
      if addr ≤ a ∧ a < addr + count then UInt8.ofNat (value / 256 ^ (a - addr))
      else mem.bytes a :=
  Backend.SelTarget.writeNat_bytes mem addr count value a

/-- A part of a writable run is writable. -/
theorem writable_sub {mem : Memory} {addr count at_ size : Nat}
    (writable : mem.writable addr count = true) (low : addr ≤ at_)
    (high : at_ + size ≤ addr + count) : mem.writable at_ size = true :=
  Backend.SelTarget.writable_sub writable low high

end Memory

namespace X64

namespace MachState

/-- The state a store of the defined word `value` of `count` bytes at `addr` leaves: the bytes
written and marked defined, everything else as it was. -/
def stored (state : MachState) (count addr : Nat) (value : BitVec 64) : MachState :=
  { state.markBytes addr count false with mem := state.mem.writeNat addr count value.toNat }

@[simp] theorem stored_regs (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).regs = state.regs := rfl
@[simp] theorem stored_rip (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).rip = state.rip := rfl
@[simp] theorem stored_flags (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).flags = state.flags := rfl
@[simp] theorem stored_world (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).world = state.world := rfl
@[simp] theorem stored_exitStatus (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).exitStatus = state.exitStatus := rfl
@[simp] theorem stored_mem (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).mem = state.mem.writeNat addr count value.toNat := rfl

/-- A store marks the bytes it writes defined and leaves the marks of the others. -/
theorem stored_undef (state : MachState) (count addr : Nat) (value : BitVec 64) (a : Nat) :
    (state.stored count addr value).undef a =
      if addr ≤ a ∧ a < addr + count then false else state.undef a := rfl

/-- A store leaves defined every byte that was defined. -/
theorem stored_undef_false {state : MachState} (count addr : Nat) (value : BitVec 64)
    (defined : ∀ a, state.undef a = false) (a : Nat) :
    (state.stored count addr value).undef a = false := by
  rw [stored_undef]; split <;> simp [defined]

/-- A store of a defined word at writable bytes gives `stored`. -/
theorem storeAt_some {state : MachState} {count addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr count = true) :
    state.storeAt count addr (some value) = some (state.stored count addr value) := by
  simp [storeAt, storeWord, writable, stored]

/-- A load depends only on the regions and on the bytes it reads and their marks. -/
theorem loadAt_congr {state state' : MachState} {count addr : Nat}
    (regions : state'.mem.regions = state.mem.regions)
    (bytes : ∀ i, i < count → state'.mem.bytes (addr + i) = state.mem.bytes (addr + i))
    (marks : ∀ i, i < count → state'.undef (addr + i) = state.undef (addr + i)) :
    state'.loadAt count addr = state.loadAt count addr := by
  have undef : state'.anyUndef addr count = state.anyUndef addr count := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [anyUndef, List.any_eq_true, List.mem_range]
    exact exists_congr fun i => and_congr_right fun lt => by rw [marks i lt]
  simp [loadAt, loadWord, (Backend.SelTarget.access_of_regions regions _ _).1,
    Backend.SelTarget.readNat_congr bytes, undef]

/-- **A load of the word just stored reads it**, its eight bytes being the word's, little-endian,
and defined. -/
theorem loadAt_stored_same8 (state : MachState) {addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr 8 = true) :
    (state.stored 8 addr value).loadAt 8 addr = some (some value) := by
  have read : (state.mem.writeNat addr 8 value.toNat).readNat addr 8 = value.toNat := by
    have := value.isLt
    simp [Memory.readNat, Memory.writeNat, Memory.writeBytes, Memory.natBytes, List.range_succ]
    omega
  have readable : (state.mem.writeNat addr 8 value.toNat).readable addr 8 = true :=
    Memory.readable_of_writable writable
  simp [loadAt, loadWord, stored, read, readable, anyUndef, markBytes]
  omega

/-- **A load of bytes apart from a store reads what it read before.** -/
theorem loadAt_stored_apart (state : MachState) {count addr : Nat} (value : BitVec 64)
    {at_ size : Nat} (apart : at_ + size ≤ addr ∨ addr + count ≤ at_) :
    (state.stored count addr value).loadAt size at_ = state.loadAt size at_ :=
  loadAt_congr rfl (fun i lt => Backend.SelTarget.writeNat_bytes_apart _ _ (by omega))
    (fun i lt => by rw [stored_undef]; simp only [ite_eq_right_iff]; omega)

/-- The address of a word addressed from `rsp`, when it does not wrap. -/
theorem addr_rsp {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    (offset : Nat) (fits : rsp.toNat + offset < 2 ^ 64) :
    state.addr { base := .rsp, disp := (offset : Int) } = some (rsp.toNat + offset) := by
  simp only [addr, held, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [show BitVec.ofInt 64 (offset : Int) = BitVec.ofNat 64 offset from by
    apply BitVec.eq_of_toNat_eq; simp]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end MachState

end X64

end Millipede
