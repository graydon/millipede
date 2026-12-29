module

public import Millipede.Target.X64.Sem
public import Millipede.Backend.SelFixed

/-!
# Loads and stores in the x86-64 machine model

The state a store leaves, `MachState.stored`, and what a load reads after it; the memory lemmas
are `Backend.SelMem`'s, restated under the names the reactor uses.
-/

namespace Millipede

namespace Memory

/-- Writing bytes preserves the memory's region list. -/
@[simp]
public theorem writeBytes_regions (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).regions = mem.regions :=
  rfl

/-- Writing a natural word preserves the memory's region list. -/
@[simp]
public theorem writeNat_regions (mem : Memory) (addr count value : Nat) :
    (mem.writeNat addr count value).regions = mem.regions :=
  rfl

/-- Writing a natural word preserves address readability. -/
@[simp]
public theorem readable_writeNat (mem : Memory) (addr count value at_ size : Nat) :
    (mem.writeNat addr count value).readable at_ size = mem.readable at_ size :=
  rfl

/-- Writing a natural word preserves address writability. -/
@[simp]
public theorem writable_writeNat (mem : Memory) (addr count value at_ size : Nat) :
    (mem.writeNat addr count value).writable at_ size = mem.writable at_ size :=
  rfl

end Memory

namespace X64

namespace MachState

/-- The state a store of a defined word leaves: the bytes written and marked defined. -/
@[expose]
public def stored (state : MachState) (count addr : Nat) (value : BitVec 64) : MachState :=
  { state.markBytes addr count false with mem := state.mem.writeNat addr count value.toNat }

/-- `MachState.stored` preserves all registers. -/
@[simp]
public theorem stored_regs (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).regs = state.regs :=
  rfl

/-- `MachState.stored` preserves `rip`. -/
@[simp]
public theorem stored_rip (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).rip = state.rip :=
  rfl

/-- `MachState.stored` preserves CPU flags. -/
@[simp]
public theorem stored_flags (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).flags = state.flags :=
  rfl

/-- `MachState.stored` preserves the event log. -/
@[simp]
public theorem stored_world (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).world = state.world :=
  rfl

/-- `MachState.stored` preserves the exit status. -/
@[simp]
public theorem stored_exitStatus (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).exitStatus = state.exitStatus :=
  rfl

/-- `MachState.stored` updates memory by `writeNat`. -/
@[simp]
public theorem stored_mem (state : MachState) (count addr : Nat) (value : BitVec 64) :
    (state.stored count addr value).mem = state.mem.writeNat addr count value.toNat :=
  rfl

/-- A store marks the bytes it writes defined and leaves the marks of the others. -/
public theorem stored_undef (state : MachState) (count addr : Nat) (value : BitVec 64) (a : Nat) :
    (state.stored count addr value).undef a =
      if addr ≤ a ∧ a < addr + count then false else state.undef a :=
  rfl

/-- A store of a defined word at writable bytes gives `stored`. -/
public theorem storeAt_some {state : MachState} {count addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr count = true) :
    state.storeAt count addr (some value) = some (state.stored count addr value) := by
  simp [storeAt, storeWord, writable, stored]

/-- A load depends only on the regions and on the bytes it reads and their marks. -/
public theorem loadAt_congr {state state' : MachState} {count addr : Nat}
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

/-- A load of the word just stored reads it. -/
public theorem loadAt_stored_same8 (state : MachState) {addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr 8 = true) :
    (state.stored 8 addr value).loadAt 8 addr = some (some value) := by
  have undef : (state.stored 8 addr value).anyUndef addr 8 = false := by
    simp [anyUndef, stored_undef]
    omega
  simp [loadAt, Backend.loadWord_writeNat writable value, undef]

/-- The address of a word addressed from `rsp`, when it does not wrap. -/
public theorem addr_rsp {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    (offset : Nat) (fits : rsp.toNat + offset < 2 ^ 64) :
    state.addr { base := .rsp, disp := (offset : Int) } = some (rsp.toNat + offset) := by
  simp only [addr, held, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [show BitVec.ofInt 64 (offset : Int) = BitVec.ofNat 64 offset from by
      apply BitVec.eq_of_toNat_eq
      simp]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end MachState

end X64

end Millipede
