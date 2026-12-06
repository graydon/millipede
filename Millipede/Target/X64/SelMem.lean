module

public import Millipede.Target.X64.SelMovesRun
public import Millipede.Target.X64.SelPattern

/-!
# Loads and stores in the machine model

Lemmas about memory, straight-line code, liveness and labels that the pieces of `select_correct`
share. `MachState.loadAt_stored_same` and `MachState.loadAt_stored_apart` read after a store,
`Writes` records what straight-line code may change, `Agrees.of_writes` and `Agrees.of_linStore`
keep agreement across such code and across a store Lin makes, `live_locOk` and `liveAt` give what
the liveness check establishes, and `labelIndex_lin` finds a label in the selected code.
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

/-- Setting `rip` changes no spot. -/
@[simp] theorem spotValue_rip (state : MachState) (rip : BitVec 64) (spot : Spot) :
    MachState.spotValue { state with rip } spot = state.spotValue spot := by
  cases spot <;> rfl

/-- Setting `rip` and the flags changes no spot. -/
@[simp] theorem spotValue_ripFlags (state : MachState) (rip : BitVec 64) (flags : Flags)
    (spot : Spot) : MachState.spotValue { state with rip, flags } spot = state.spotValue spot := by
  cases spot <;> rfl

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
    Writes (regs ++ regs') (words ++ words') first third :=
  ⟨fun r h => by simp only [List.mem_append, not_or] at h; rw [two.regs r h.2, one.regs r h.1],
    fun r h => two.defRegs r (one.defRegs r h), fun a h => by
      rw [two.bytes a (fun w hw => h w (by simp [hw])),
        one.bytes a (fun w hw => h w (by simp [hw]))],
    two.regions.trans one.regions, fun h => two.defined (one.defined h), two.world.trans one.world,
    two.exitStatus.trans one.exitStatus⟩

theorem mono {regs regs' : List Reg} {words words' : List Nat} {state next : MachState}
    (writes : Writes regs words state next) (subRegs : ∀ r ∈ regs, r ∈ regs')
    (subWords : ∀ w ∈ words, w ∈ words') : Writes regs' words' state next :=
  { writes with
    regs := fun r h => writes.regs r (fun m => h (subRegs r m))
    bytes := fun a h => writes.bytes a (fun w hw => h w (subWords w hw)) }

/-- Setting `rip` and the flags changes nothing `Writes` tracks. -/
theorem ripFlags (state : MachState) (rip : BitVec 64) (flags : Flags) :
    Writes [] [] state { state with rip, flags } :=
  ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, rfl, fun h => h, rfl, rfl⟩

/-- Setting `rip` changes nothing `Writes` tracks. -/
theorem rip (state : MachState) (rip : BitVec 64) : Writes [] [] state { state with rip } :=
  ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, rfl, fun h => h, rfl, rfl⟩

/-- Setting a register to a value writes that register. -/
theorem setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    Writes [r] [] state (state.setReg r value) :=
  ⟨fun other h => by simp at h; simp [MachState.setReg, h],
    fun other h => by by_cases e : other = r <;> simp [MachState.setReg, e, h],
    fun _ _ => rfl, rfl, fun h => h, rfl, rfl⟩

/-- Setting a register and `rip` writes the register. -/
theorem setRegRip (state : MachState) (r : Reg) (value rip : BitVec 64) :
    Writes [r] [] state { state.setReg r value with rip } :=
  ((Writes.setReg state r value).trans (Writes.rip _ rip)).mono (by simp) (by simp)

/-- A store of a word writes its eight bytes. -/
theorem stored (state : MachState) (addr : Nat) (value : BitVec 64) :
    Writes [] [addr] state (state.stored 8 addr value) :=
  ⟨fun _ _ => rfl, fun _ h => h,
    fun a h => Memory.writeNat_bytes_apart _ _ (by have := h addr (by simp); omega), rfl,
    MachState.stored_undef_false 8 addr value, rfl, rfl⟩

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

/-- Storing a word and setting `rip` writes the word. -/
theorem storedRip (state : MachState) (addr : Nat) (value rip : BitVec 64) :
    Writes [] [addr] state { state.stored 8 addr value with rip } :=
  ((Writes.stored state addr value).trans (Writes.rip _ rip)).mono (by simp) (by simp)

end Writes

/-! ## Moves -/

theorem srcValue_imm (state : MachState) (value : Nat) :
    state.srcValue (.imm value) = some (BitVec.ofNat 64 value) := rfl

theorem ofNat_wordOf (value : Nat) : BitVec.ofNat 64 (wordOf value) = BitVec.ofNat 64 value := by
  apply BitVec.eq_of_toNat_eq; simp [wordOf]

/-- Moving a source into a register leaves its word there and writes nothing else. -/
theorem run_moveTo_reg (scratch d : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : state.srcValue src = some value) :
    ∃ next, execStraight (moveTo scratch (.reg d) src) state = some next ∧
      next.regs d = some value ∧ Writes [d] [] state next ∧ next.flags = state.flags := by
  have setReg := fun (v : BitVec 64) => Writes.setRegRip state d v state.rip
  rcases src with (s | m) | imm
  · by_cases same : d = s
    · subst same
      exact ⟨state, by simp [moveTo, execStraight], held, (Writes.refl _).mono (by simp) (by simp),
        rfl⟩
    · exact ⟨_, by simp_all [moveTo, execStraight, execPlain, MachState.srcValue,
        MachState.spotValue], by simp [MachState.setReg], setReg value, rfl⟩
  · exact ⟨_, by simp_all [moveTo, execStraight, execPlain, MachState.srcValue,
      MachState.spotValue], by simp [MachState.setReg], setReg value, rfl⟩
  · simp only [srcValue_imm, Option.some.injEq] at held; subst held
    exact ⟨{ state.setReg d (BitVec.ofNat 64 (wordOf imm)) with rip := state.rip },
      by simp [moveTo, execStraight, execPlain], by simp [MachState.setReg, ofNat_wordOf],
      setReg _, rfl⟩

/-- Storing a register to a writable word leaves the register's word there and writes nothing but
the word. -/
theorem run_store64 {state : MachState} {m : Mem} {a : Nat} {s : Reg} {value : BitVec 64}
    (addr : state.addr m = some a) (writable : state.mem.writable a 8 = true)
    (held : state.regs s = some value) :
    ∃ next, execStraight [.store64 m s] state = some next ∧ next.spotValue (.mem m) = some value ∧
      Writes [] [a] state next ∧ next.flags = state.flags := by
  refine ⟨{ state.stored 8 a value with rip := state.rip }, ?_, ?_, Writes.storedRip _ _ _ _, rfl⟩
  · simp [execStraight, execPlain, held, MachState.store, addr, MachState.storeAt_some value writable]
  · have addr' : MachState.addr { state.stored 8 a value with rip := state.rip } m = some a := addr
    simp only [MachState.spotValue, MachState.load, addr', Option.bind_eq_bind, Option.bind_some]
    exact congrArg (·.bind id) (MachState.loadAt_stored_same8 state value writable)

/-- Moving a source to a writable word whose address does not use the scratch register leaves the
source's word there and writes nothing but the word and the scratch register. -/
theorem run_moveTo_mem {scratch : Reg} {state : MachState} {m : Mem} {a : Nat} {src : Src}
    {value : BitVec 64} (addr : state.addr m = some a) (writable : state.mem.writable a 8 = true)
    (base : m.base ≠ scratch) (held : state.srcValue src = some value) :
    ∃ next, execStraight (moveTo scratch (.mem m) src) state = some next ∧
      next.spotValue (.mem m) = some value ∧ Writes [scratch] [a] state next ∧
      next.flags = state.flags := by
  -- through the scratch register: load the source there, then store it
  have through : ∀ src' : Src, state.srcValue src' = some value →
      moveTo scratch (.mem m) src' = moveTo scratch (.reg scratch) src' ++ [.store64 m scratch] →
      ∃ next, execStraight (moveTo scratch (.mem m) src') state = some next ∧
        next.spotValue (.mem m) = some value ∧ Writes [scratch] [a] state next ∧
        next.flags = state.flags := by
    intro src' held' split
    obtain ⟨loaded, runLoad, valueLoad, writesLoad, flagsLoad⟩ := run_moveTo_reg scratch scratch src' held'
    obtain ⟨stored, runStore, valueStore, writesStore, flagsStore⟩ := run_store64 (state := loaded)
      (m := m) (by rw [← addr]; simp only [MachState.addr, writesLoad.regs _ (by simpa using base)])
      (by rwa [Memory.writable, writesLoad.regions]) valueLoad
    exact ⟨stored, by rw [split, execStraight_append, runLoad, Option.bind_some, runStore],
      valueStore, (writesLoad.trans writesStore).mono (by simp) (by simp), flagsStore.trans flagsLoad⟩
  rcases src with (s | m') | imm
  · obtain ⟨next, ran, value', writes, flags⟩ := run_store64 addr writable held
    exact ⟨next, ran, value', writes.mono (by simp) (by simp), flags⟩
  · by_cases same : m = m'
    · subst same
      exact ⟨state, by simp [moveTo, execStraight], held, (Writes.refl _).mono (by simp) (by simp),
        rfl⟩
    · exact through _ held (by simp [moveTo, same])
  · exact through _ held (by simp [moveTo])

/-! ## Runs that keep `rsp` -/

/-- Whether an instruction leaves `rsp` alone: it writes no register but one other than `rsp`,
and neither pushes nor pops. -/
def Instr.keepsRsp : Instr → Bool
  | .movRR dst _ | .movRI dst _ | .load64 dst _ | .load32 dst _ | .load16 dst _ | .load8 dst _
  | .lea dst _ | .aluRR _ dst _ | .aluRI _ dst _ | .imulRR dst _ | .shiftCL _ dst | .shiftI _ dst _
  | .notR dst | .setcc _ dst => dst != .rsp
  | .push _ | .pop _ | .ret => false
  | _ => true

/-- An instruction that keeps `rsp` leaves it as it was. -/
theorem execPlain_rsp {state next : MachState} {rip : BitVec 64} {instr : Instr}
    (keeps : instr.keepsRsp = true) (ran : execPlain state rip instr = some next) :
    next.regs .rsp = state.regs .rsp := by
  have setReg : ∀ (st : MachState) (d : Reg) (v : BitVec 64), d ≠ .rsp →
      (st.setReg d v).regs .rsp = st.regs .rsp := fun st d v ne => by
    simp [MachState.setReg, Ne.symm ne]
  have store : ∀ (st st' : MachState) (count : Nat) (m : Mem) (v : BitVec 64),
      st.store count m v = some st' → st'.regs .rsp = st.regs .rsp := fun st st' count m v h => by
    simp only [MachState.store, Option.bind_eq_bind] at h
    cases ha : st.addr m <;> simp only [ha, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    obtain ⟨_, rfl⟩ := MachState.storeAt_some_iff.mp h; rfl
  cases instr <;> simp only [Instr.keepsRsp, bne_iff_ne, ne_eq, Bool.false_eq_true] at keeps <;>
    simp only [execPlain, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at ran
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := ran; simp [setReg _ _ _ keeps]; done)
    | (obtain ⟨_, _, _, _, rfl⟩ := ran; simp [setReg _ _ _ keeps]; done)
    | (subst ran; simp [setReg _ _ _ keeps]; done)
    | (obtain ⟨_, _, rfl⟩ := ran; split <;> simp [setReg _ _ _ keeps]; done)
    | (obtain ⟨_, _, _, _, rfl⟩ := ran; split <;> simp [setReg _ _ _ keeps]; done)
    | (obtain ⟨_, _, _, hst, h⟩ := ran; subst h; have := store _ _ _ _ _ hst; exact this)
    | (obtain ⟨_, _, _, _, rfl⟩ := ran; rfl)
    | (split <;> simp [setReg _ _ _ keeps])
    | (split at ran <;> simp only [Option.bind_eq_some_iff] at ran <;>
        obtain ⟨_, _, _, _, ran⟩ := ran <;> split at ran <;> cases ran <;>
        simp [MachState.setReg])

/-- A run of straight-line instructions that keep `rsp` leaves it as it was. -/
theorem execStraight_rsp :
    ∀ {piece : List Instr} {state next : MachState}, (∀ instr ∈ piece, instr.keepsRsp = true) →
      execStraight piece state = some next → next.regs .rsp = state.regs .rsp
  | [], _, _, _, ran => by simp [execStraight] at ran; rw [ran]
  | instr :: rest, state, next, keeps, ran => by
    simp only [execStraight, Option.bind_eq_some_iff] at ran
    obtain ⟨mid, hexec, ran⟩ := ran
    rw [execStraight_rsp (fun i hi => keeps i (by simp [hi])) ran,
      execPlain_rsp (keeps instr (by simp)) hexec]

/-- **A straight-line piece that keeps `rsp` runs in `stepCode`** from its first index to the
index after it, with `rsp` in bounds before every step when it is at the start. -/
theorem codeSteps_keepsRsp (code : List Instr) {low high : Nat} {piece : List Instr} {start : Nat}
    {state final : MachState} (straight : ∀ instr ∈ piece, instr.isStraight = true)
    (keeps : ∀ instr ∈ piece, instr.keepsRsp = true)
    (at_ : ∀ i (h : i < piece.length), code[start + i]? = some piece[i])
    (bound : ∃ r, state.regs .rsp = some r ∧ low ≤ r.toNat ∧ r.toNat ≤ high)
    (ran : execStraight piece state = some final) :
    CodeStepsIn code low high start state (start + piece.length) final :=
  codeSteps_straight code low high piece start state final straight at_
    (fun k st _ ranK => by
      rw [execStraight_rsp (fun i hi => keeps i (List.mem_of_mem_take hi)) ranK]; exact bound)
    ran

/-- Two runs of `stepCode` one after the other make one. -/
theorem CodeStepsIn.trans {code : List Instr} {low high : Nat} {pc mid pc' : Nat}
    {state middle state' : MachState} (first : CodeStepsIn code low high pc state mid middle)
    (second : CodeStepsIn code low high mid middle pc' state') :
    CodeStepsIn code low high pc state pc' state' := by
  induction first with
  | refl => exact second
  | step pc state next _ _ bound stepped _ ih => exact .step _ _ _ _ _ bound stepped (ih second)

/-- Straight-line code that writes no word leaves memory as it was. -/
theorem Writes.mem_eq {regs : List Reg} {state next : MachState} (writes : Writes regs [] state next) :
    next.mem = state.mem := by
  have bytes : next.mem.bytes = state.mem.bytes := funext fun a => writes.bytes a (by simp)
  cases hn : next.mem; cases hs : state.mem
  have := writes.regions; simp_all

end X64

end Millipede

namespace Millipede.X64

open Millipede.Backend

open Millipede.Lin (Loc)

/-! ## Words of the frame that Lin does not see -/

/-- The data block lies below the saved registers and the return address. -/
theorem Frame.dataOffset_le_stackBytes (frame : Frame) : frame.dataOffset ≤ frame.bodyBytes ∧
    frame.bodyBytes ≤ frame.stackBytes := by
  have := frame.data_below_saved
  simp only [Frame.stackBytes, Frame.rbpOffset]
  omega

/-- Whether the eight bytes at `w` lie in the frame below its data block, in the outgoing
arguments, the save slots or the spill slots, which Lin does not see. -/
def FrameAt.Private (frameAt : FrameAt) (frame : Frame) (w : Nat) : Prop :=
  frameAt.rsp.toNat ≤ w ∧ w + 8 ≤ frameAt.rsp.toNat + frame.dataOffset

/-- A byte of a private word is in the call's stack, hidden from Lin and outside the saved
area. -/
theorem FrameAt.private_byte {frameAt : FrameAt} {frame : Frame} {w a : Nat}
    (priv : frameAt.Private frame w) (low : w ≤ a) (high : a < w + 8)
    (frameTop : frameAt.rsp.toNat + frame.stackBytes = frameAt.top)
    (below : frameAt.low ≤ frameAt.rsp.toNat) :
    inRange frameAt.low (frameAt.top - frameAt.low) a = true ∧
      frameAt.hidden frame a = true ∧ frameAt.savedArea frame a = false := by
  have := frame.dataOffset_le_stackBytes
  unfold Private at priv
  have range : inRange frameAt.low (frameAt.top - frameAt.low) a = true := by
    simp [inRange]; omega
  refine ⟨range, ?_, ?_⟩
  · simp only [FrameAt.hidden, range, ite_true]; simp [FrameAt.inData, inRange]; omega
  · simp [FrameAt.savedArea, inRange]; omega

/-- **Agrees survives straight-line code that writes only registers other than `rsp` and private
words of the frame.** The new Lin state has the same memory and events, every register written
that is callee-saved is one the prologue saved, and every location live in the new Lin state
holds its word in the new machine state. -/
theorem Agrees.of_writes {ctx : SelCtx} {frameAt : FrameAt} {lin lin' : Lin.State (Loc Reg) 64}
    {mach mach' : MachState} {regs : List Reg} {words : List Nat}
    (agrees : Agrees ctx frameAt lin mach) (writes : Writes regs words mach mach')
    (noRsp : Reg.rsp ∉ regs) (saved : ∀ r ∈ regs, r ∈ calleeSaved → r ∈ ctx.frame.savedRegs)
    (priv : ∀ w ∈ words, frameAt.Private ctx.frame w)
    (mem : lin'.mem = lin.mem) (world : lin'.world = lin.world)
    (live : ∀ loc, (ctx.live.liveBefore lin'.pc).contains (locIndex loc) = true →
      mach'.spotValue (ctx.spot loc) = some (lin'.vals loc)) :
    Agrees ctx frameAt lin' mach' := by
  -- a byte outside the stack, or in the data block, or in the saved area, is in no word written
  have privByte := fun w hw a (low : w ≤ a) (high : a < w + 8) =>
    FrameAt.private_byte (priv w hw) low high agrees.frameTop agrees.stackWritable.1
  have kept : ∀ a, (∀ w ∈ words, ¬ (w ≤ a ∧ a < w + 8)) → mach'.mem.bytes a = mach.mem.bytes a :=
    fun a h => writes.bytes a fun w hw => by have := h w hw; omega
  have writable : ∀ addr count, mach'.mem.writable addr count = mach.mem.writable addr count :=
    fun _ _ => by simp [Memory.writable, writes.regions]
  have readable : ∀ addr count, mach'.mem.readable addr count = mach.mem.readable addr count :=
    fun _ _ => by simp [Memory.readable, writes.regions]
  refine
    { agrees with
      live := live
      rsp := (writes.regs .rsp noRsp).trans agrees.rsp
      mem := ?_
      callerKept := fun a caller outside => by
        rw [kept a fun w hw inW => by simp_all [(privByte w hw a inW.1 inW.2).1]]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [kept a fun w hw inW => by simp_all [(privByte w hw a inW.1 inW.2).2.2]]
        exact agrees.savedKept a inSaved
      world := writes.world.trans (agrees.world.trans world.symm)
      running := writes.exitStatus.trans agrees.running
      stackWritable := ⟨agrees.stackWritable.1, by rw [writable]; exact agrees.stackWritable.2⟩
      defined := writes.defined agrees.defined
      regions := writes.regions.trans agrees.regions
      savedDefined := fun r hr => writes.defRegs r (agrees.savedDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [writes.regs r (fun w => notSaved (saved r w callee))]
        exact agrees.unsavedKept r callee notSaved
      leaveView := fun a h => agrees.leaveView a (by rw [← mem]; exact h) }
  rw [mem]
  exact
    { agree := fun a notHidden => by
        rw [kept a fun w hw inW => by simp_all [(privByte w hw a inW.1 inW.2).2.1]]
        exact agrees.mem.agree a notHidden
      readable := fun a h => by rw [readable]; exact agrees.mem.readable a h
      writable := fun a h => by rw [writable]; exact agrees.mem.writable a h }

/-- A byte of the saved area is in the call's stack and hidden from Lin. -/
theorem FrameAt.savedArea_hidden {frameAt : FrameAt} {frame : Frame} {a : Nat}
    (inSaved : frameAt.savedArea frame a = true)
    (frameTop : frameAt.rsp.toNat + frame.stackBytes = frameAt.top)
    (below : frameAt.low ≤ frameAt.rsp.toNat) : frameAt.hidden frame a = true := by
  have := frame.dataOffset_le_stackBytes
  have := frame.data_below_saved
  simp only [FrameAt.savedArea, inRange, Bool.and_eq_true, decide_eq_true_eq] at inSaved
  have range : inRange frameAt.low (frameAt.top - frameAt.low) a = true := by
    simp [inRange]; omega
  simp only [FrameAt.hidden, range, ite_true]; simp [FrameAt.inData, inRange]; omega

/-- A byte outside the call's stack that the caller hides is hidden from Lin. -/
theorem FrameAt.callerHidden_hidden {frameAt : FrameAt} {frame : Frame} {a : Nat}
    (caller : frameAt.callerHidden a = true)
    (outside : inRange frameAt.low (frameAt.top - frameAt.low) a = false) :
    frameAt.hidden frame a = true := by
  simp [FrameAt.hidden, outside, caller]

/-- Every byte of a run Lin may write is visible to Lin. -/
theorem _root_.Millipede.Backend.MemView.writable_visible {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {addr count : Nat}
    (writable : linMem.writable addr count = true) {a : Nat} (low : addr ≤ a)
    (high : a < addr + count) : hidden a = false := by
  have := Memory.writable_of_writable writable (i := a - addr) (by omega)
  rw [show addr + (a - addr) = a by omega] at this
  exact (view.readable a (by simpa using Memory.readable_of_writable this)).2

/-- Each byte of a readable run is readable. -/
theorem Memory.readable_byte {mem : Memory} {addr count i : Nat}
    (readable : mem.readable addr count = true) (lt : i < count) :
    mem.readable (addr + i) 1 = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at readable
  simpa [Memory.readable] using readable i lt

/-- **A load Lin makes reads the same word on the machine**, when Lin's memory is a view of the
machine's and every byte is defined. -/
theorem _root_.Millipede.Backend.MemView.loadAt {linMem : Memory} {mach : MachState} {hidden : Nat → Bool}
    (view : MemView linMem mach.mem hidden) (defined : ∀ a, mach.undef a = false)
    {count addr : Nat} {value : BitVec 64} (load : loadWord 64 linMem count addr = some value) :
    mach.loadAt count addr = some (some value) := by
  simp only [loadWord] at load
  split at load
  · rename_i readable
    simp only [Option.some.injEq] at load; subst load
    have each := fun i (lt : i < count) => view.readable _ (Memory.readable_byte readable lt)
    rw [MachState.loadAt_eq (Memory.readable_of_each fun i lt => (each i lt).1)
      (fun i _ => defined _), Memory.readNat_congr (mem := linMem)
      (fun i lt => view.agree _ (each i lt).2)]
  · cases load

/-- **Agrees survives a store that Lin makes.** When Lin stores `count` bytes of `value` at
`addr`, the machine may store them at the same address, and the stored state agrees with Lin's
state after the store when every location live there holds its word. -/
theorem Agrees.of_linStore {ctx : SelCtx} {frameAt : FrameAt} {lin lin' : Lin.State (Loc Reg) 64}
    {mach : MachState} {count addr : Nat} {value : BitVec 64} {linMem : Memory}
    (agrees : Agrees ctx frameAt lin mach)
    (store : storeWord lin.mem count addr value = some linMem)
    (mem : lin'.mem = linMem) (world : lin'.world = lin.world) (rip : BitVec 64)
    (live : ∀ loc, (ctx.live.liveBefore lin'.pc).contains (locIndex loc) = true →
      (mach.stored count addr value).spotValue (ctx.spot loc) = some (lin'.vals loc)) :
    mach.mem.writable addr count = true ∧
      Agrees ctx frameAt lin' { mach.stored count addr value with rip } := by
  -- Lin writes only bytes it sees, so the machine may write them and no hidden byte changes
  obtain ⟨linWritable, rfl⟩ := storeWord_some.mp store
  have visible := fun a => agrees.mem.writable_visible linWritable (a := a)
  refine ⟨Memory.writable_of_each fun i lt => agrees.mem.writable _
    (Memory.writable_of_writable linWritable lt), ?_⟩
  have hiddenKept : ∀ a, frameAt.hidden ctx.frame a = true →
      (mach.mem.writeNat addr count value.toNat).bytes a = mach.mem.bytes a := fun a h =>
    Memory.writeNat_bytes_apart _ _ (Classical.byContradiction fun _ => by
      simp_all [visible a (by omega) (by omega)])
  have below := agrees.stackWritable.1
  exact
    { agrees with
      live := live
      mem :=
        { agree := fun a notHidden => by
            rw [mem]; simp only [MachState.stored_mem, Memory.writeNat_bytes]
            split
            · rfl
            · exact agrees.mem.agree a notHidden
          readable := fun a h => by
            rw [mem] at h; simpa using agrees.mem.readable a (by simpa using h)
          writable := fun a h => by
            rw [mem] at h; simpa using agrees.mem.writable a (by simpa using h) }
      callerKept := fun a caller outside => by
        rw [MachState.stored_mem, hiddenKept a (FrameAt.callerHidden_hidden caller outside)]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [MachState.stored_mem,
          hiddenKept a (FrameAt.savedArea_hidden inSaved agrees.frameTop below)]
        exact agrees.savedKept a inSaved
      world := agrees.world.trans world.symm
      stackWritable := ⟨below, by simpa using agrees.stackWritable.2⟩
      defined := MachState.stored_undef_false count addr value agrees.defined
      leaveView := fun a h => agrees.leaveView a (by
        rw [mem] at h; simpa [leaveFrame, Memory.readable] using h) }

/-- A word addressed from `rsp` that is private to the frame loads as before after a store that
Lin makes. -/
theorem Agrees.load_linStore {ctx : SelCtx} {frameAt : FrameAt} {lin : Lin.State (Loc Reg) 64}
    {mach : MachState} {count addr : Nat} {value : BitVec 64} {linMem : Memory}
    (agrees : Agrees ctx frameAt lin mach)
    (store : storeWord lin.mem count addr value = some linMem) {offset : Nat}
    (priv : frameAt.Private ctx.frame (frameAt.rsp.toNat + offset)) :
    (mach.stored count addr value).load 8 { base := .rsp, disp := (offset : Int) } =
      mach.load 8 { base := .rsp, disp := (offset : Int) } := by
  have linWritable := (storeWord_some.mp store).1
  have fits : frameAt.rsp.toNat + offset < 2 ^ 64 := by
    have := agrees.noWrap; have := agrees.frameTop
    have := (Frame.dataOffset_le_stackBytes ctx.frame); unfold FrameAt.Private at priv; omega
  have held : (mach.stored count addr value).regs .rsp = some frameAt.rsp := agrees.rsp
  simp only [MachState.load, MachState.addr_rsp held offset fits,
    MachState.addr_rsp agrees.rsp offset fits, Option.bind_eq_bind, Option.bind_some]
  -- a byte both written and in the word would be visible and hidden at once
  have apart : ∀ i, i < 8 → frameAt.rsp.toNat + offset + i < addr ∨
      addr + count ≤ frameAt.rsp.toNat + offset + i := fun i lt =>
    Classical.byContradiction fun _ => by
      have := (FrameAt.private_byte priv (a := frameAt.rsp.toNat + offset + i) (by omega)
        (by omega) agrees.frameTop agrees.stackWritable.1).2.1
      simp_all [agrees.mem.writable_visible linWritable (a := frameAt.rsp.toNat + offset + i)
        (by omega) (by omega)]
  rw [MachState.loadAt_congr (state := mach) (state' := mach.stored count addr value) rfl
    (fun i lt => Memory.writeNat_bytes_apart _ _ (apart i lt))
    (fun i lt => by
      rw [MachState.stored_undef]; simp only [ite_eq_right_iff]; have := apart i lt; omega)]

end Millipede.X64

namespace Millipede.Backend

open Millipede.Lin (Instr)

/-! ## Liveness holds only locations the code reads -/

theorem mem_insertSorted {x n : Nat} : ∀ {l : List Nat}, x ∈ insertSorted n l ↔ x = n ∨ x ∈ l
  | [] => by simp [insertSorted]
  | m :: rest => by
    have := mem_insertSorted (x := x) (n := n) (l := rest)
    simp only [insertSorted]
    split <;> (try split) <;> simp_all <;> grind

theorem mem_unionSorted {x : Nat} : ∀ (extra base : List Nat),
    x ∈ unionSorted extra base ↔ x ∈ extra ∨ x ∈ base
  | [], base => by simp [unionSorted]
  | n :: rest, base => by
    have := mem_unionSorted (x := x) rest (insertSorted n base)
    simp only [unionSorted, List.foldl_cons] at this ⊢
    rw [this, mem_insertSorted]; simp only [List.mem_cons]; grind

/-- Every slot an array of live sets holds is read by an instruction of the code. -/
def LiveUsed (code : List (Instr Nat)) (live : Array (List Nat)) : Prop :=
  ∀ slots ∈ live.toList, ∀ x ∈ slots, ∃ instr ∈ code, x ∈ usesOf instr

theorem mem_liveOutOf {code : List (Instr Nat)} {live : Array (List Nat)} {pc x : Nat}
    {instr : Instr Nat} (h : x ∈ liveOutOf code live pc instr) :
    ∃ slots ∈ live.toList, x ∈ slots := by
  unfold liveOutOf at h
  suffices ∀ (qs : List Nat) (init : List Nat),
      x ∈ qs.foldl (fun acc q => unionSorted (live.getD q []) acc) init →
      x ∈ init ∨ ∃ slots ∈ live.toList, x ∈ slots by simpa using this _ _ h
  intro qs
  induction qs with
  | nil => exact fun _ h => .inl h
  | cons q rest ih =>
    intro init h
    rcases ih _ h with h | h
    · rcases (mem_unionSorted _ _).mp h with h | h
      · unfold Array.getD at h
        split at h
        · exact .inr ⟨_, Array.getElem_mem_toList .., h⟩
        · simp at h
      · exact .inl h
    · exact .inr h

theorem livenessPass_used (code : List (Instr Nat)) (live : Array (List Nat))
    (used : LiveUsed code live) : LiveUsed code (livenessPass code live) := by
  unfold livenessPass
  suffices ∀ (items : List (Instr Nat × Nat)), (∀ item ∈ items, item.1 ∈ code) →
      ∀ acc, LiveUsed code acc → LiveUsed code (items.foldl (fun acc (instr, pc) =>
        let out : List Nat := liveOutOf code acc pc instr
        let kept : List Nat := out.filter fun x => !(defsOf instr).contains x
        acc.set! pc (unionSorted (usesOf instr) (unionSorted kept []))) acc) from
    this _ (fun item h => by
      have := List.mem_zipIdx' (x := item.1) (i := item.2) (List.mem_reverse.mp h)
      rw [this.2]; exact List.getElem_mem _) live used
  intro items
  induction items with
  | nil => exact fun _ _ h => h
  | cons item rest ih =>
    intro inCode acc h
    apply ih (fun i hi => inCode i (by simp [hi]))
    intro slots hslots x hx
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hslots
    rcases List.mem_or_eq_of_mem_set hslots with hslots | rfl
    · exact h slots hslots x hx
    simp only [mem_unionSorted, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · exact ⟨item.1, inCode item (by simp), hx⟩
    · obtain ⟨s, hs, hxs⟩ := mem_liveOutOf (List.mem_filter.mp hx).1
      exact h s hs x hxs

theorem liveness_used (code : List (Instr Nat)) :
    ∀ slots ∈ liveness code, ∀ x ∈ slots, ∃ instr ∈ code, x ∈ usesOf instr := by
  unfold liveness
  suffices ∀ fuel live, LiveUsed code live → LiveUsed code (livenessIter code fuel live) from
    this _ _ (by intro slots h; simp at h; obtain ⟨_, rfl⟩ := h; simp)
  intro fuel
  induction fuel with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    intro live h
    simp only [livenessIter]
    split
    · exact h
    · exact ih _ (livenessPass_used code live h)
end Millipede.Backend

namespace Millipede.X64

open Millipede.Backend
open Millipede.Lin (Loc)

/-! ## Liveness of a selected function -/

/-- The numbered instruction reads the numbers of the locations the instruction reads. -/
theorem usesOf_instrIndex (instr : Lin.Instr (Loc Reg)) :
    Backend.usesOf (instrIndex instr) = (Backend.usesOf instr).map locIndex := by
  have operandLocs_operandIndex (op : Lin.Operand (Loc Reg)) :
      Backend.operandLocs (operandIndex op) = (Backend.operandLocs op).map locIndex := by
    cases op <;> rfl
  cases instr <;> simp [instrIndex, Backend.usesOf, operandLocs_operandIndex, List.flatMap_map,
    List.map_flatMap]

/-- The numbered instruction writes the numbers of the locations the instruction writes. -/
theorem defsOf_instrIndex (instr : Lin.Instr (Loc Reg)) :
    Backend.defsOf (instrIndex instr) = (Backend.defsOf instr).map locIndex := by
  cases instr <;> simp [instrIndex, Backend.defsOf]

theorem Reg.num_inj {r r' : Reg} (h : r.num = r'.num) : r = r' := by
  cases r <;> cases r' <;> simp_all [Reg.num]

/-- Distinct locations have distinct numbers. -/
theorem locIndex_inj {loc loc' : Loc Reg} (h : locIndex loc = locIndex loc') : loc = loc' := by
  have numLt (r : Reg) : r.num < 16 := by cases r <;> decide
  cases loc <;> cases loc' <;> simp only [locIndex] at h
  · rw [Reg.num_inj h]
  all_goals first | (congr 1; omega) | (have := numLt ‹Reg›; omega)

/-- A location is among the numbered ones exactly when its number is. -/
theorem contains_map_locIndex {locs : List (Loc Reg)} {loc : Loc Reg} :
    (locs.map locIndex).contains (locIndex loc) = true ↔ loc ∈ locs := by
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨l, hl, e⟩ => locIndex_inj e ▸ hl, fun h => ⟨loc, h, rfl⟩⟩

/-- The locations an instruction reads are among those it names. -/
theorem usesOf_sub_instrLocs (instr : Lin.Instr (Loc Reg)) :
    ∀ loc ∈ Backend.usesOf instr, loc ∈ instrLocs instr := by
  have same (op : Lin.Operand (Loc Reg)) : Backend.operandLocs op = operandLocs op := by
    cases op <;> rfl
  cases instr <;> simp only [Backend.usesOf, instrLocs, same] <;> intro loc h <;>
    simp_all [List.mem_flatMap]

/-- **Every live location is one selection accepts.** Liveness holds only locations that some
instruction reads, and `select` checked those. -/
theorem live_locOk {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} (ok : SelectOk fn instrs)
    {pc : Nat} {loc : Loc Reg}
    (live : ((SelCtx.ofFn fn).live.liveBefore pc).contains (locIndex loc) = true) :
    locOk fn loc = true := by
  simp only [SelCtx.ofFn, liveInfo, LiveInfo.liveBefore, List.contains_iff_mem] at live
  obtain ⟨slots, hslots, hx⟩ : ∃ slots ∈ Backend.liveness (fn.code.map instrIndex),
      locIndex loc ∈ slots := by
    rw [List.getD_eq_getElem?_getD] at live
    cases h : (Backend.liveness (fn.code.map instrIndex))[pc]? <;> simp only [h] at live
    · simp at live
    · exact ⟨_, List.mem_of_getElem? h, live⟩
  obtain ⟨numbered, hnum, huse⟩ := Backend.liveness_used _ slots hslots _ hx
  obtain ⟨instr, hinstr, rfl⟩ := List.mem_map.mp hnum
  rw [usesOf_instrIndex] at huse
  obtain ⟨loc', hloc', e⟩ := List.mem_map.mp huse
  rw [← locIndex_inj e]
  exact ok.locs _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨instr, hinstr, usesOf_sub_instrLocs instr loc' hloc'⟩))

/-- A function whose liveness passes the check has no fault at any instruction. -/
theorem LiveInfo.faultAt_of_check {info : LiveInfo} {params : List (Loc Reg)}
    (check : info.check params = none) {pc : Nat} {instr : Lin.Instr Nat}
    (at_ : info.code[pc]? = some instr) : info.faultAt pc instr = none := by
  simp only [LiveInfo.check] at check
  split at check
  · cases check
  · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at check
    exact check (instr, pc) (List.mem_zipIdx_iff_getElem?.mpr at_)

/-- The liveness facts at one instruction of a selected function: what it reads is live before
it, and what is live after it is written by it or live before it. This is proof-only evidence. -/
structure LiveAt (fn : Lin.Fn (Loc Reg)) (pc : Nat) (instr : Lin.Instr (Loc Reg)) : Prop where
  /-- every location the instruction reads is live before it -/
  reads : ∀ loc ∈ Backend.usesOf instr,
    ((SelCtx.ofFn fn).live.liveBefore pc).contains (locIndex loc) = true
  /-- every location live before a successor is written by the instruction or live before it -/
  after : ∀ q ∈ Backend.successors (SelCtx.ofFn fn).live.code pc (instrIndex instr), ∀ loc,
    ((SelCtx.ofFn fn).live.liveBefore q).contains (locIndex loc) = true →
    loc ∈ Backend.defsOf instr ∨ ((SelCtx.ofFn fn).live.liveBefore pc).contains (locIndex loc) = true

theorem liveAt {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} (ok : SelectOk fn instrs) {pc : Nat}
    {instr : Lin.Instr (Loc Reg)} (at_ : fn.code[pc]? = some instr) : LiveAt fn pc instr := by
  have none := LiveInfo.faultAt_of_check ok.live (pc := pc) (instr := instrIndex instr)
    (by simp [SelCtx.ofFn, liveInfo, at_])
  simp only [LiveInfo.faultAt] at none
  split at none
  · cases none
  rename_i noRead
  split at none
  · cases none
  rename_i closed
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_false,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at noRead closed
  refine ⟨fun loc h => noRead _ (by rw [usesOf_instrIndex]; exact List.mem_map_of_mem h),
    fun q hq loc live => ?_⟩
  refine (Classical.em _).elim .inr fun before => .inl (Classical.byContradiction fun notDef => ?_)
  have := closed (locIndex loc) (List.mem_flatMap.mpr ⟨q, hq, List.contains_iff_mem.mp live⟩)
  rw [defsOf_instrIndex] at this
  have := mt contains_map_locIndex.mp notDef
  simp_all

/-- A register live before a successor of an instruction is live after it. -/
theorem regLiveAfter_of_succ {fn : Lin.Fn (Loc Reg)} {pc q : Nat} {instr : Lin.Instr (Loc Reg)}
    (at_ : fn.code[pc]? = some instr)
    (succ : q ∈ Backend.successors (SelCtx.ofFn fn).live.code pc (instrIndex instr)) {r : Reg}
    (live : ((SelCtx.ofFn fn).live.liveBefore q).contains (locIndex (.reg r)) = true) :
    (SelCtx.ofFn fn).live.regLiveAfter pc r = true := by
  have code : (SelCtx.ofFn fn).live.code[pc]? = some (instrIndex instr) := by
    simp [SelCtx.ofFn, liveInfo, at_]
  simp only [LiveInfo.regLiveAfter, code, LiveInfo.liveAfter, List.contains_iff_mem,
    List.mem_flatMap]
  exact ⟨q, succ, by simpa [locIndex] using live⟩

/-- Labels are found in the numbered code where they are in the code. -/
theorem findLabel_instrIndex (l : Nat) :
    ∀ code : List (Lin.Instr (Loc Reg)), Lin.findLabel (code.map instrIndex) l = Lin.findLabel code l
  | [] => rfl
  | instr :: rest => by
    have := findLabel_instrIndex l rest
    cases instr <;> simp [Lin.findLabel, instrIndex, this]

end Millipede.X64

namespace Millipede.X64

open Millipede.Backend
open Millipede.Lin (Loc)

/-! ## Where a label is in the selected code -/

theorem moveTo_noLabel (scratch : Reg) (dst : Spot) (src : Src) (x : Nat) :
    Instr.label x ∉ moveTo scratch dst src := by
  cases dst <;> rcases src with (_ | _) | _ <;> simp [moveTo] <;> split <;> simp

theorem movesCode_noLabel (scratch : Reg) (moves : List Move) (x : Nat) :
    Instr.label x ∉ movesCode scratch moves := by
  simp [movesCode, moveTo_noLabel]

theorem parallelMove_noLabel {temp scratch : Reg} {moves : List Move} {code : List Instr}
    (h : parallelMove temp scratch moves = .ok code) (x : Nat) : Instr.label x ∉ code := by
  simp only [parallelMove, Functor.map, Except.map] at h
  repeat (split at h <;> try (cases h; done))
  cases h; exact movesCode_noLabel _ _ x

theorem toReg_noLabel (scratch : Reg) (src : Src) (x : Nat) :
    Instr.label x ∉ (toReg scratch src).code := by
  rcases src with (_ | _) | _ <;> simp [toReg, moveTo_noLabel]

theorem toAluSrc_noLabel (scratch : Reg) (src : Src) (x : Nat) :
    Instr.label x ∉ (toAluSrc scratch src).code := by
  rcases src with (_ | _) | value <;> simp [toAluSrc, toReg, moveTo_noLabel]
  split <;> simp

/-- The only label in the pattern of an instruction at `pc` is the instruction's own, when it is
a label, or the pattern's fresh label `freshBase + pc`. -/
theorem selectInstr_label {ctx : SelCtx} {pc : Nat} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : selectInstr ctx pc instr = .ok pat) {x : Nat}
    (mem : Instr.label x ∈ pat) : instr = .label x ∨ x = ctx.freshBase + pc := by
  have alu : ∀ op dst src, aluInstr op dst src ≠ .label x := fun _ _ src => by
    cases src <;> simp [aluInstr]
  cases instr <;>
    simp only [selectInstr, selectCall, selectSyscall, selectRet, SelCtx.disp, bind, Except.bind,
      pure, Except.pure, SelCtx.refuse] at h <;>
    (repeat (split at h <;> try (cases h; done))) <;>
    simp only [Except.ok.injEq] at h <;> subst h <;>
    (try cases ‹Flat.BinOp›) <;> (try cases ‹Flat.Width›) <;>
    simp [selectBin, selectAlu, selectMul, selectSetcc, selectShift, selectDiv, finish, loadInstr,
      storeInstr, stackArgCode, epilogue, moveTo_noLabel, toReg_noLabel, toAluSrc_noLabel,
      (alu _ _ _).symm] at mem
  all_goals first
    | (right; exact mem)
    | (left; rw [mem])
    | exact absurd mem (parallelMove_noLabel ‹_› x)
    | (rcases mem with mem | mem <;> exact absurd mem (parallelMove_noLabel ‹_› x))
    | (split at mem <;> simp_all [moveTo_noLabel])

theorem prologue_noLabel {ctx : SelCtx} {params : List Spot} {code : List Instr}
    (h : prologue ctx params = .ok code) (x : Nat) : Instr.label x ∉ code := by
  simp only [prologue, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  -- every check refuses or goes on; the code is the pushes and the parallel move
  repeat (split at h <;> try (cases h; done))
  all_goals
    simp only [Except.ok.injEq] at h; subst h
    simp [parallelMove_noLabel ‹parallelMove _ _ _ = .ok _›]

/-- A label in the code selected for a list of instructions comes from one of them: it is that
instruction's own label or its pattern's fresh label. -/
theorem selectCode_label {ctx : SelCtx} {x : Nat} :
    ∀ (code : List (Lin.Instr (Loc Reg))) (start : Nat) (out : List Instr),
      selectCode ctx start code = .ok out → Instr.label x ∈ out →
      ∃ i instr, code[i]? = some instr ∧ (instr = .label x ∨ x = ctx.freshBase + (start + i))
  | [], _, out, h, mem => by simp only [selectCode, Except.ok.injEq] at h; subst h; simp at mem
  | instr :: rest, start, out, h, mem => by
    simp only [selectCode, bind, Except.bind, pure, Except.pure] at h
    repeat (split at h <;> try (cases h; done))
    rename_i pat hpat _ restCode hrest
    cases h
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨0, instr, rfl, by simpa using selectInstr_label hpat mem⟩
    · obtain ⟨i, found, hi, which⟩ := selectCode_label rest (start + 1) restCode hrest mem
      exact ⟨i + 1, found, by simpa using hi, which.imp id fun e => by omega⟩

/-- The first `label l` of a Lin function is where `findLabel` finds it. -/
theorem findLabel_spec {l : Nat} :
    ∀ {code : List (Lin.Instr (Loc Reg))} {q : Nat}, Lin.findLabel code l = some q →
      code[q]? = some (.label l) ∧ ∀ p, p < q → code[p]? ≠ some (.label l)
  | [], _, h => by simp [Lin.findLabel] at h
  | instr :: rest, q, h => by
    by_cases here : instr = .label l
    · subst here; simp only [Lin.findLabel, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun p lt => by omega⟩
    -- otherwise the label is found in the rest, one index further on
    have later : (Lin.findLabel rest l).map (· + 1) = some q := by
      cases instr <;> simp_all [Lin.findLabel]
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp later
    obtain ⟨at_, before⟩ := findLabel_spec hq'
    refine ⟨by simpa using at_, fun p lt => ?_⟩
    cases p with
    | zero => simpa using here
    | succ p => simpa using before p (by omega)

theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | a :: rest, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.foldr_cons]; omega
    · have := le_foldr_max h; simp only [List.foldr_cons]; omega

/-- Every label the Lin code names is below the first fresh label. -/
theorem label_lt_freshBase {fn : Lin.Fn (Loc Reg)} {pc : Nat} {instr : Lin.Instr (Loc Reg)}
    (at_ : fn.code[pc]? = some instr) {l : Nat} (mem : l ∈ instrLabels instr) :
    l < (SelCtx.ofFn fn).freshBase := by
  have := le_foldr_max (l := fn.code.flatMap instrLabels) (List.mem_flatMap.mpr
    ⟨instr, List.mem_of_getElem? at_, mem⟩)
  simp only [SelCtx.ofFn]; omega

/-- **Where a label is in the selected code.** When the pattern of the instruction at `pc` holds
`label x` first at index `k`, and no instruction before `pc` is `label x` or has `x` as its fresh
label, the selected code holds `label x` first at `patternStart fn pc + k`. -/
theorem labelIndex_at {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} (h : select fn = .ok instrs)
    {pc : Nat} {instr : Lin.Instr (Loc Reg)} (at_ : fn.code[pc]? = some instr)
    {pat : List Instr} (hpat : selectInstr (SelCtx.ofFn fn) pc instr = .ok pat) {x k : Nat}
    (first : pat.findIdx? (· == .label x) = some k)
    (noLin : ∀ p, p < pc → fn.code[p]? ≠ some (.label x))
    (noFresh : ∀ p, p < pc → x ≠ (SelCtx.ofFn fn).freshBase + p) :
    labelIndex instrs x = some (patternStart fn pc + k) := by
  obtain ⟨pat', hpat', ⟨before, after, split, hlen⟩, -, -⟩ := pattern_at h at_
  rw [hpat] at hpat'; cases hpat'
  -- the code before the pattern is the prologue and the patterns of the instructions before `pc`
  obtain ⟨-, -, -, pro, body, hpro, hbody, rfl⟩ := select_ok h
  obtain ⟨upTo, rest, hupTo, -, hbodyEq⟩ := selectCode_append_ok _ (fn.code.take pc)
    (fn.code.drop pc) 0 body (by rw [List.take_append_drop]; exact hbody)
  have hstart : patternStart fn pc = pro.length + upTo.length := by
    simp only [patternStart, hpro, hupTo, Except.toOption, Option.getD_some]
  have hbefore : before = pro ++ upTo := by
    rw [hbodyEq, ← List.append_assoc, List.append_assoc before] at split
    exact (List.append_inj split (by simp; omega)).1.symm
  have noLabel : ∀ i ∈ before, (i == Instr.label x) = false := by
    intro i hi
    rw [hbefore] at hi
    refine beq_false_of_ne fun e => ?_
    subst e
    rcases List.mem_append.mp hi with hi | hi
    · exact prologue_noLabel hpro x hi
    · obtain ⟨j, found, hj, which⟩ := selectCode_label _ 0 upTo hupTo hi
      have lt : j < pc := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
      simp only [List.getElem?_take, lt, ↓reduceIte] at hj
      rcases which with rfl | e
      · exact noLin j lt hj
      · exact noFresh j lt (by simpa using e)
  rw [labelIndex, split, List.append_assoc, List.findIdx?_append,
    List.findIdx?_eq_none_iff.mpr noLabel, List.findIdx?_append, first]
  simp [hlen]; omega


/-- **A jump to a Lin label lands at the pattern of the label.** -/
theorem labelIndex_lin {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} (h : select fn = .ok instrs)
    {pc : Nat} {instr : Lin.Instr (Loc Reg)} (at_ : fn.code[pc]? = some instr) {l : Nat}
    (named : l ∈ instrLabels instr) {q : Nat} (found : Lin.findLabel fn.code l = some q) :
    labelIndex instrs l = some (patternStart fn q) := by
  obtain ⟨atLabel, before⟩ := findLabel_spec found
  have := labelIndex_at h atLabel (pat := [.label l]) (by simp [selectInstr]) (k := 0) (by simp)
    before (fun p _ e => by have := label_lt_freshBase at_ named; omega)
  simpa using this

end Millipede.X64
