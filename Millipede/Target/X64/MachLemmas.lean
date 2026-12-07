module

public import Millipede.Target.X64.Sem

/-!
# Loads and stores in the x86-64 machine model

Lemmas about memory and about the x86-64 machine state that the proofs of selection and of the
reactor share: what a write of bytes keeps, when an access fits a writable range, and what a load
reads after a store, `MachState.loadAt_stored_same` and `MachState.loadAt_stored_apart`.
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
      else mem.bytes a := by
  simp only [writeNat, writeBytes, show (natBytes value count).length = count by simp [natBytes]]
  split
  · simp [natBytes, List.getD_eq_getElem?_getD, show a - addr < count by omega]
  · rfl

/-- A write of a number leaves every byte outside its range as it was. -/
theorem writeNat_bytes_apart (mem : Memory) {addr count : Nat} (value : Nat) {a : Nat}
    (apart : a < addr ∨ addr + count ≤ a) :
    (mem.writeNat addr count value).bytes a = mem.bytes a := by
  rw [writeNat_bytes, ite_eq_right_iff.mpr (by omega)]

/-- Reading `count + 1` bytes reads the byte at `addr` as the low byte and the `count` bytes after
it as the rest. -/
theorem readNat_succ (mem : Memory) (addr count : Nat) :
    mem.readNat addr (count + 1) = mem.readNat (addr + 1) count * 256 + (mem.bytes addr).toNat := by
  simp only [readNat, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero]
  congr 2
  simp only [Nat.succ_eq_add_one, Nat.add_comm _ 1, Nat.add_assoc, Nat.add_left_comm addr 1]

/-- A read depends only on the bytes it reads. -/
theorem readNat_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readNat addr count = mem.readNat addr count := by
  induction count generalizing addr with
  | zero => rfl
  | succ count ih =>
    rw [readNat_succ, readNat_succ, ih (fun i lt => by
      have := same (i + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 i]),
      show mem'.bytes addr = mem.bytes addr from same 0 (by omega)]

/-- Bytes that hold the little-endian bytes of a number read back as the number truncated to
them. -/
theorem readNat_of_bytes (mem : Memory) (addr count value : Nat)
    (holds : ∀ i, i < count → mem.bytes (addr + i) = UInt8.ofNat (value / 256 ^ i)) :
    mem.readNat addr count = value % 256 ^ count := by
  induction count generalizing addr value with
  | zero => simp [readNat, Nat.mod_one]
  | succ count ih =>
    rw [readNat_succ, ih (addr + 1) (value / 256) (fun i lt => by
        have := holds (i + 1) (by omega)
        rw [Nat.add_assoc, Nat.add_comm 1 i, this, Nat.pow_succ', Nat.div_div_eq_div_mul]),
      show mem.bytes addr = _ from holds 0 (by omega), Nat.pow_succ', Nat.mod_mul]
    simp
    omega

/-- **A written number reads back truncated.** -/
theorem readNat_writeNat (mem : Memory) (addr count value : Nat) :
    (mem.writeNat addr count value).readNat addr count = value % 256 ^ count :=
  readNat_of_bytes _ _ _ _ fun i lt => by rw [writeNat_bytes]; simp [lt]

/-- A run of bytes is readable when each byte is. -/
theorem readable_of_each {mem : Memory} {addr count : Nat}
    (each : ∀ i, i < count → mem.readable (addr + i) 1 = true) : mem.readable addr count = true := by
  simp only [readable, List.all_eq_true, List.mem_range] at each ⊢
  intro i lt; simpa using each i lt

/-- A run of bytes is writable when each byte is. -/
theorem writable_of_each {mem : Memory} {addr count : Nat}
    (each : ∀ i, i < count → mem.writable (addr + i) 1 = true) : mem.writable addr count = true := by
  simp only [writable, List.all_eq_true, List.mem_range] at each ⊢
  intro i lt; simpa using each i lt

/-- Each byte of a writable run is writable. -/
theorem writable_of_writable {mem : Memory} {addr count i : Nat}
    (writable : mem.writable addr count = true) (lt : i < count) :
    mem.writable (addr + i) 1 = true := by
  simp only [Memory.writable, List.all_eq_true, List.mem_range] at writable
  simpa [Memory.writable] using writable i lt

/-- A part of a writable run is writable. -/
theorem writable_sub {mem : Memory} {addr count at_ size : Nat}
    (writable : mem.writable addr count = true) (low : addr ≤ at_)
    (high : at_ + size ≤ addr + count) : mem.writable at_ size = true :=
  writable_of_each fun i lt => by
    have := writable_of_writable writable (i := at_ + i - addr) (by omega)
    rwa [show addr + (at_ + i - addr) = at_ + i by omega] at this

/-- A writable run is readable. -/
theorem readable_of_writable {mem : Memory} {addr count : Nat}
    (writable : mem.writable addr count = true) : mem.readable addr count = true := by
  simp only [Memory.writable, Memory.readable, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true] at writable ⊢
  intro i lt
  obtain ⟨region, member, -, contains⟩ := writable i lt
  exact ⟨region, member, contains⟩

end Memory

/-- A store succeeds exactly at writable bytes, and writes the word's bytes. -/
theorem storeWord_some {mem mem' : Memory} {count addr : Nat} {value : BitVec 64} :
    storeWord mem count addr value = some mem' ↔
      mem.writable addr count = true ∧ mem' = mem.writeNat addr count value.toNat := by
  unfold storeWord; split <;> simp_all; exact eq_comm

/-- A word truncated to eight bytes is the word. -/
@[simp] theorem BitVec.ofNat_toNat_mod_eight (value : BitVec 64) :
    BitVec.ofNat 64 (value.toNat % 256 ^ 8) = value := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show value.toNat < 256 ^ 8 from by
    have := value.isLt; simpa using this)]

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

/-- A store of a defined word succeeds only at writable bytes, and gives `stored`. -/
theorem storeAt_some_iff {state next : MachState} {count addr : Nat} {value : BitVec 64} :
    state.storeAt count addr (some value) = some next ↔
      state.mem.writable addr count = true ∧ next = state.stored count addr value := by
  cases w : state.mem.writable addr count
  · simp [storeAt, storeWord, w]
  · rw [storeAt_some value w]; simp [eq_comm]

/-- A load of readable, defined bytes reads the number they hold. -/
theorem loadAt_eq {state : MachState} {count addr : Nat}
    (readable : state.mem.readable addr count = true)
    (defined : ∀ i, i < count → state.undef (addr + i) = false) :
    state.loadAt count addr = some (some (BitVec.ofNat 64 (state.mem.readNat addr count))) := by
  have none : state.anyUndef addr count = false := by
    simp only [anyUndef, List.any_eq_false, List.mem_range]; simp_all
  simp [loadAt, loadWord, readable, none]

/-- A load depends only on the regions and on the bytes it reads and their marks. -/
theorem loadAt_congr {state state' : MachState} {count addr : Nat}
    (regions : state'.mem.regions = state.mem.regions)
    (bytes : ∀ i, i < count → state'.mem.bytes (addr + i) = state.mem.bytes (addr + i))
    (marks : ∀ i, i < count → state'.undef (addr + i) = state.undef (addr + i)) :
    state'.loadAt count addr = state.loadAt count addr := by
  have readable : state'.mem.readable addr count = state.mem.readable addr count := by
    simp [Memory.readable, regions]
  have undef : state'.anyUndef addr count = state.anyUndef addr count := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [anyUndef, List.any_eq_true, List.mem_range]
    exact exists_congr fun i => and_congr_right fun lt => by rw [marks i lt]
  simp [loadAt, loadWord, readable, Memory.readNat_congr bytes, undef]

/-- **A load of the bytes just stored reads the stored word, truncated.** -/
theorem loadAt_stored_same (state : MachState) {count addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr count = true) :
    (state.stored count addr value).loadAt count addr =
      some (some (BitVec.ofNat 64 (value.toNat % 256 ^ count))) := by
  rw [loadAt_eq (by simpa using Memory.readable_of_writable writable)
    (fun i lt => by rw [stored_undef]; simp; omega)]
  simp [Memory.readNat_writeNat]

/-- A load of eight bytes just stored reads the stored word. -/
theorem loadAt_stored_same8 (state : MachState) {addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr 8 = true) :
    (state.stored 8 addr value).loadAt 8 addr = some (some value) := by
  rw [loadAt_stored_same state value writable, BitVec.ofNat_toNat_mod_eight]

/-- **A load of bytes apart from a store reads what it read before.** -/
theorem loadAt_stored_apart (state : MachState) {count addr : Nat} (value : BitVec 64)
    {at_ size : Nat} (apart : at_ + size ≤ addr ∨ addr + count ≤ at_) :
    (state.stored count addr value).loadAt size at_ = state.loadAt size at_ :=
  loadAt_congr rfl (fun i lt => Memory.writeNat_bytes_apart _ _ (by omega))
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
