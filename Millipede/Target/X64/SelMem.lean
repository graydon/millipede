module

public import Millipede.Target.X64.SelMovesRun

/-!
# Loads and stores in the machine model

Lemmas about byte memory and about the machine's loads and stores, which the proofs of the pieces
of `Select.Statement` share. A store writes the little-endian bytes of a word and leaves every
other byte, the regions and the registers alone, so a load of the same bytes gives the word back
truncated to its width, and a load of other bytes gives what it gave before.

`Memory.readNat_writeNat` reads back a written number and `Memory.readNat_congr` says that a read
depends only on the bytes it reads. `MachState.stored` is the state a defined store leaves, and
`MachState.storeAt_some` says when a store gives it. `MachState.loadAt_stored_same` and
`MachState.loadAt_stored_apart` are the two load-after-store lemmas, and `MachState.addr_rsp`
computes the address of a word of the frame addressed from `rsp`.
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
  have length : (natBytes value count).length = count := by simp [natBytes]
  simp only [writeNat, writeBytes, length]
  split
  · rename_i h
    simp [natBytes, List.getD_eq_getElem?_getD, show a - addr < count by omega]
  · simp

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

/-- A write of a number leaves a read of bytes apart from it as it was. -/
theorem readNat_writeNat_apart (mem : Memory) {addr count : Nat} (value : Nat) {at_ size : Nat}
    (apart : at_ + size ≤ addr ∨ addr + count ≤ at_) :
    (mem.writeNat addr count value).readNat at_ size = mem.readNat at_ size :=
  readNat_congr fun i lt => writeNat_bytes_apart mem value (by omega)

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

/-- A load reads the number its bytes hold. -/
theorem loadWord_eq {mem : Memory} {count addr : Nat} (readable : mem.readable addr count = true) :
    loadWord 64 mem count addr = some (BitVec.ofNat 64 (mem.readNat addr count)) := by
  simp [loadWord, readable]

/-- A store writes the word's bytes. -/
theorem storeWord_eq {mem : Memory} {count addr : Nat} (value : BitVec 64)
    (writable : mem.writable addr count = true) :
    storeWord mem count addr value = some (mem.writeNat addr count value.toNat) := by
  simp [storeWord, writable]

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
  simp [storeAt, storeWord_eq value writable, stored]

/-- A store of a defined word succeeds only at writable bytes, and gives `stored`. -/
theorem storeAt_some_iff {state next : MachState} {count addr : Nat} {value : BitVec 64} :
    state.storeAt count addr (some value) = some next ↔
      state.mem.writable addr count = true ∧ next = state.stored count addr value := by
  constructor
  · intro h
    cases w : state.mem.writable addr count
    · simp [storeAt, storeWord, w] at h
    · rw [storeAt_some value w] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · rintro ⟨w, rfl⟩; exact storeAt_some value w

/-- A load of readable, defined bytes reads the number they hold. -/
theorem loadAt_eq {state : MachState} {count addr : Nat}
    (readable : state.mem.readable addr count = true)
    (defined : ∀ i, i < count → state.undef (addr + i) = false) :
    state.loadAt count addr = some (some (BitVec.ofNat 64 (state.mem.readNat addr count))) := by
  have none : state.anyUndef addr count = false := by
    simp only [anyUndef, List.any_eq_false, List.mem_range]
    intro i lt; simp [defined i lt]
  simp [loadAt, loadWord_eq readable, none]

/-- A load depends only on the regions and on the bytes it reads and their marks. -/
theorem loadAt_congr {state state' : MachState} {count addr : Nat}
    (regions : state'.mem.regions = state.mem.regions)
    (bytes : ∀ i, i < count → state'.mem.bytes (addr + i) = state.mem.bytes (addr + i))
    (marks : ∀ i, i < count → state'.undef (addr + i) = state.undef (addr + i)) :
    state'.loadAt count addr = state.loadAt count addr := by
  have readable : state'.mem.readable addr count = state.mem.readable addr count := by
    simp [Memory.readable, regions]
  have undef : state'.anyUndef addr count = state.anyUndef addr count := by
    simp only [anyUndef]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    constructor <;> rintro ⟨i, lt, h⟩ <;> exact ⟨i, lt, by first | rwa [marks i lt] at h | rwa [← marks i lt] at h⟩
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

/-! ## What straight-line code changes -/

/-- What a run of straight-line code may change: the registers of `regs`, keeping each register
that holds a value defined, and the eight-byte words at the addresses of `words`, and nothing else
but `rip` and the flags. A state whose bytes are all defined stays so. This is proof-only
evidence. -/
structure Writes (regs : List Reg) (words : List Nat) (state next : MachState) : Prop where
  /-- every register outside `regs` is unchanged -/
  regs : ∀ r, r ∉ regs → next.regs r = state.regs r
  /-- a register that holds a value still holds one -/
  defRegs : ∀ r, (state.regs r).isSome → (next.regs r).isSome
  /-- every byte outside the words is unchanged -/
  bytes : ∀ a, (∀ w ∈ words, a < w ∨ w + 8 ≤ a) → next.mem.bytes a = state.mem.bytes a
  /-- the regions are unchanged -/
  regions : next.mem.regions = state.mem.regions
  /-- a state whose bytes are all defined stays so -/
  defined : (∀ a, state.undef a = false) → ∀ a, next.undef a = false
  /-- the events are unchanged -/
  world : next.world = state.world
  /-- the exit status is unchanged -/
  exitStatus : next.exitStatus = state.exitStatus

namespace Writes

theorem refl (state : MachState) : Writes [] [] state state :=
  ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, rfl, fun h => h, rfl, rfl⟩

theorem trans {regs regs' : List Reg} {words words' : List Nat} {first second third : MachState}
    (one : Writes regs words first second) (two : Writes regs' words' second third) :
    Writes (regs ++ regs') (words ++ words') first third where
  regs r h := by
    simp only [List.mem_append, not_or] at h; rw [two.regs r h.2, one.regs r h.1]
  defRegs r h := two.defRegs r (one.defRegs r h)
  bytes a h := by
    rw [two.bytes a (fun w hw => h w (by simp [hw])), one.bytes a (fun w hw => h w (by simp [hw]))]
  regions := two.regions.trans one.regions
  defined h := two.defined (one.defined h)
  world := two.world.trans one.world
  exitStatus := two.exitStatus.trans one.exitStatus

theorem mono {regs regs' : List Reg} {words words' : List Nat} {state next : MachState}
    (writes : Writes regs words state next) (subRegs : ∀ r ∈ regs, r ∈ regs')
    (subWords : ∀ w ∈ words, w ∈ words') : Writes regs' words' state next where
  regs r h := writes.regs r (fun m => h (subRegs r m))
  defRegs := writes.defRegs
  bytes a h := writes.bytes a (fun w hw => h w (subWords w hw))
  regions := writes.regions
  defined := writes.defined
  world := writes.world
  exitStatus := writes.exitStatus

/-- Setting `rip` and the flags changes nothing `Writes` tracks. -/
theorem ripFlags (state : MachState) (rip : BitVec 64) (flags : Flags) :
    Writes [] [] state { state with rip, flags } :=
  ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, rfl, fun h => h, rfl, rfl⟩

/-- Setting `rip` changes nothing `Writes` tracks. -/
theorem rip (state : MachState) (rip : BitVec 64) : Writes [] [] state { state with rip } :=
  ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, rfl, fun h => h, rfl, rfl⟩

/-- Setting a register to a value writes that register. -/
theorem setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    Writes [r] [] state (state.setReg r value) where
  regs other h := by simp at h; simp [MachState.setReg, h]
  defRegs other h := by by_cases e : other = r <;> simp [MachState.setReg, e, h]
  bytes _ _ := rfl
  regions := rfl
  defined h := h
  world := rfl
  exitStatus := rfl

/-- A store of a word writes its eight bytes. -/
theorem stored (state : MachState) (addr : Nat) (value : BitVec 64) :
    Writes [] [addr] state (state.stored 8 addr value) where
  regs _ _ := rfl
  defRegs _ h := h
  bytes a h := Memory.writeNat_bytes_apart _ _ (by have := h addr (by simp); omega)
  regions := rfl
  defined h := MachState.stored_undef_false 8 addr value h
  world := rfl
  exitStatus := rfl

/-- A register outside `regs` keeps its spot value. -/
theorem spotValue_reg {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : Writes regs words state next) {r : Reg} (h : r ∉ regs) :
    next.spotValue (.reg r) = state.spotValue (.reg r) := writes.regs r h

/-- A word addressed from `rsp`, apart from every word written, loads as it did, when `rsp` is
not written and every byte is defined. -/
theorem load_apart {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : Writes regs words state next) (noRsp : Reg.rsp ∉ regs)
    (defined : ∀ a, state.undef a = false) {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    {offset : Nat} (fits : rsp.toNat + offset < 2 ^ 64)
    (apart : ∀ w ∈ words, rsp.toNat + offset + 8 ≤ w ∨ w + 8 ≤ rsp.toNat + offset) :
    next.load 8 { base := .rsp, disp := (offset : Int) } =
      state.load 8 { base := .rsp, disp := (offset : Int) } := by
  have held' : next.regs .rsp = some rsp := (writes.regs .rsp noRsp).trans held
  simp only [MachState.load, MachState.addr_rsp held offset fits,
    MachState.addr_rsp held' offset fits, Option.bind_eq_bind, Option.bind_some]
  rw [MachState.loadAt_congr writes.regions
    (fun i lt => writes.bytes _ (fun w hw => by have := apart w hw; omega))
    (fun i _ => by rw [writes.defined defined, defined])]

end Writes

end X64

end Millipede
