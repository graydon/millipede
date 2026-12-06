module

public import Millipede.Target.X64.SelOkLaws
public import Millipede.Backend.SelMem

/-!
# Straight-line x86-64 code

The tools the proofs of x86-64's pieces of selection share. `run` runs a list of instructions one
after another as `exec` does, and `straight_of_run` turns such a run into `Straight` when every
instruction is one that `keepsRsp` accepts. `Writes.setReg` and `Writes.stored` say what one
instruction writes, `spotValue_slot` reads a frame word as the operand `[rsp + offset]`, and
`loadAt_stored_same` and `loadAt_stored_apart` read memory after a store. `run_moveTo` runs a move
between spots.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes)

/-! ## Runs of straight-line code -/

/-- Whether an instruction runs as `exec` gives it and leaves `rsp` alone: it writes no register
but one other than `rsp`, and neither pushes, pops, jumps nor calls. -/
def keepsRsp : Instr → Bool
  | .movRR dst _ | .movRI dst _ | .load64 dst _ | .load32 dst _ | .load16 dst _ | .load8 dst _
  | .lea dst _ | .aluRR _ dst _ | .aluRI _ dst _ | .imulRR dst _ | .shiftCL _ dst | .shiftI _ dst _
  | .notR dst | .setcc _ dst => dst != .rsp
  | .store64 .. | .store32 .. | .store16 .. | .store8 .. | .div _ | .testRR .. => true
  | _ => false

/-- An instruction that `keepsRsp` accepts is plain. -/
theorem ctl_of_keepsRsp {instr : Instr} (keeps : keepsRsp instr = true) :
    ctlOf instr = .plain := by
  cases instr <;> simp_all [keepsRsp, ctlOf]

/-- The state a store of the defined word `value` of `count` bytes at `addr` leaves. -/
def stored (state : MachState) (count addr : Nat) (value : BitVec 64) : MachState :=
  { state.markBytes addr count false with mem := state.mem.writeNat addr count value.toNat }

/-- A store of a defined word at writable bytes gives `stored`. -/
theorem storeAt_some {state : MachState} {count addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr count = true) :
    state.storeAt count addr (some value) = some (stored state count addr value) := by
  simp [MachState.storeAt, storeWord, writable, stored]

/-- A store of a defined word succeeds only at writable bytes, and gives `stored`. -/
theorem storeAt_some_iff {state next : MachState} {count addr : Nat} {value : BitVec 64} :
    state.storeAt count addr (some value) = some next ↔
      state.mem.writable addr count = true ∧ next = stored state count addr value := by
  cases w : state.mem.writable addr count
  · simp [MachState.storeAt, storeWord, w]
  · rw [storeAt_some value w]; simp [eq_comm]

/-- An instruction that `keepsRsp` accepts leaves `rsp` as it was. -/
theorem execPlain_rsp {state next : MachState} {rip : BitVec 64} {instr : Instr}
    (keeps : keepsRsp instr = true) (ran : execPlain state rip instr = some next) :
    next.regs .rsp = state.regs .rsp := by
  have setReg : ∀ (st : MachState) (d : Reg) (v : BitVec 64), d ≠ .rsp →
      (st.setReg d v).regs .rsp = st.regs .rsp := fun st d v ne => by
    simp [MachState.setReg, Ne.symm ne]
  have store : ∀ (st st' : MachState) (count : Nat) (m : Mem) (v : BitVec 64),
      st.store count m v = some st' → st'.regs .rsp = st.regs .rsp := fun st st' count m v h => by
    simp only [MachState.store, Option.bind_eq_bind] at h
    cases ha : st.addr m <;> simp only [ha, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    obtain ⟨_, rfl⟩ := storeAt_some_iff.mp h; rfl
  cases instr <;> simp only [keepsRsp, bne_iff_ne, ne_eq, Bool.false_eq_true] at keeps <;>
    simp only [execPlain, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at ran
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

/-- Run instructions one after another as `exec` runs each, leaving `rip` as it is. -/
def run : List Instr → MachState → Option MachState
  | [], state => some state
  | instr :: rest, state => (execPlain state state.rip instr).bind (run rest)

@[simp] theorem run_nil (state : MachState) : run [] state = some state := rfl

@[simp] theorem run_cons (instr : Instr) (rest : List Instr) (state : MachState) :
    run (instr :: rest) state = (execPlain state state.rip instr).bind (run rest) := rfl

theorem run_append (first second : List Instr) (state : MachState) :
    run (first ++ second) state = (run first state).bind (run second) := by
  induction first generalizing state with
  | nil => rfl
  | cons instr rest ih => simp only [List.cons_append, run_cons]; cases execPlain state state.rip instr <;> simp [ih]

/-- **A run of instructions that `keepsRsp` accepts is straight.** -/
theorem straight_of_run : ∀ {code : List Instr} {state final : MachState},
    code.all keepsRsp = true → run code state = some final → target.Straight code state final
  | [], _, _, _, ran => by cases ran; exact .nil _
  | instr :: rest, state, final, keeps, ran => by
    simp only [List.all_cons, Bool.and_eq_true] at keeps
    simp only [run_cons, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, hexec, ran⟩ := ran
    exact .cons instr rest state middle final (ctl_of_keepsRsp keeps.1)
      hexec (execPlain_rsp keeps.1 hexec) (straight_of_run keeps.2 ran)

/-! ## What instructions write -/

/-- Changing only the registers, keeping each of `regs` and each that holds a value, writes `regs`. -/
theorem writes_regs {regs : List Reg} {state : MachState} {newRegs : Reg → Option (BitVec 64)}
    (kept : ∀ r, r ∉ regs → newRegs r = state.regs r)
    (defRegs : ∀ r, (state.regs r).isSome → (newRegs r).isSome) :
    target.Writes regs [] state { state with regs := newRegs } :=
  ⟨⟨kept, defRegs, rfl, rfl⟩, fun _ _ => rfl, rfl, fun h => h⟩

/-- `Writes.trans` over x86-64's registers. -/
theorem writes_trans {regs regs' : List Reg} {words words' : List Nat} {first second third : MachState}
    (one : target.Writes regs words first second) (two : target.Writes regs' words' second third) :
    target.Writes (regs ++ regs') (words ++ words') first third :=
  one.trans two

/-- `Writes.mono` over x86-64's registers. -/
theorem writes_mono {regs regs' : List Reg} {words words' : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (subRegs : ∀ r ∈ regs, r ∈ regs')
    (subWords : ∀ w ∈ words, w ∈ words') : target.Writes regs' words' state next :=
  writes.mono subRegs subWords

/-- A register outside those written keeps its value. -/
theorem writes_kept {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) {r : Reg} (h : r ∉ regs) :
    next.regs r = state.regs r :=
  writes.regs r h

/-- Code that writes no word leaves memory as it was. -/
theorem writes_mem {regs : List Reg} {state next : MachState}
    (writes : target.Writes regs [] state next) : next.mem = state.mem :=
  writes.mem_eq

/-- Setting the next address and the flags writes nothing `Writes` tracks. -/
theorem writes_ripFlags {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (rip : BitVec 64) (flags : Flags) :
    target.Writes regs words state { next with rip, flags } :=
  ⟨⟨writes.regs, writes.defRegs, writes.world, writes.exitStatus⟩, writes.bytes, writes.regions,
    writes.defined⟩

/-- Setting the next address writes nothing `Writes` tracks. -/
theorem writes_rip {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (rip : BitVec 64) :
    target.Writes regs words state { next with rip } :=
  writes_ripFlags writes rip next.flags

/-- Setting a register to a value writes that register. -/
theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes ([r] : List Reg) [] state (state.setReg r value) :=
  writes_regs (fun other h => ite_eq_right fun e => h (by rw [e]; exact List.mem_singleton_self _))
    (fun other h => by by_cases e : other = r <;> simp [e, h])

/-- A store of a word writes its eight bytes. -/
theorem writes_stored (state : MachState) (addr : Nat) (value : BitVec 64) :
    target.Writes [] [addr] state (stored state 8 addr value) :=
  ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩,
    fun a h => SelTarget.writeNat_bytes_apart _ _ (by have := h addr (by simp); omega), rfl,
    fun defined a => by
      show (if addr ≤ a ∧ a < addr + 8 then false else state.undef a) = false
      split
      · rfl
      · exact defined a⟩

/-! ## Loads and stores -/

/-- A word truncated to eight bytes is the word. -/
theorem ofNat_toNat_mod_eight (value : BitVec 64) :
    BitVec.ofNat 64 (value.toNat % 256 ^ 8) = value := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show value.toNat < 256 ^ 8 from by have := value.isLt; simpa using this)]

/-- Bytes that hold the little-endian bytes of a number read back as the number truncated to
them. -/
theorem readNat_of_bytes (mem : Memory) (addr count value : Nat)
    (holds : ∀ i, i < count → mem.bytes (addr + i) = UInt8.ofNat (value / 256 ^ i)) :
    mem.readNat addr count = value % 256 ^ count := by
  induction count generalizing addr value with
  | zero => simp [Memory.readNat, Nat.mod_one]
  | succ count ih =>
    rw [SelTarget.readNat_succ, ih (addr + 1) (value / 256) (fun i lt => by
        have := holds (i + 1) (by omega)
        rw [Nat.add_assoc, Nat.add_comm 1 i, this, Nat.pow_succ', Nat.div_div_eq_div_mul]),
      show mem.bytes addr = _ from holds 0 (by omega), Nat.pow_succ', Nat.mod_mul]
    simp
    omega

/-- **A written number reads back truncated.** -/
theorem readNat_writeNat (mem : Memory) (addr count value : Nat) :
    (mem.writeNat addr count value).readNat addr count = value % 256 ^ count :=
  readNat_of_bytes _ _ _ _ fun i lt => by rw [SelTarget.writeNat_bytes]; simp [lt]

/-- A load of readable, defined bytes reads the number they hold. -/
theorem loadAt_eq {state : MachState} {count addr : Nat}
    (readable : state.mem.readable addr count = true)
    (defined : ∀ i, i < count → state.undef (addr + i) = false) :
    state.loadAt count addr = some (some (BitVec.ofNat 64 (state.mem.readNat addr count))) := by
  have none : state.anyUndef addr count = false := by
    simp only [MachState.anyUndef, List.any_eq_false, List.mem_range]; simp_all
  simp [MachState.loadAt, loadWord, readable, none]

/-- A load depends only on the regions and on the bytes it reads and their marks. -/
theorem loadAt_congr {state state' : MachState} {count addr : Nat}
    (regions : state'.mem.regions = state.mem.regions)
    (bytes : ∀ i, i < count → state'.mem.bytes (addr + i) = state.mem.bytes (addr + i))
    (marks : ∀ i, i < count → state'.undef (addr + i) = state.undef (addr + i)) :
    state'.loadAt count addr = state.loadAt count addr := by
  have undef : state'.anyUndef addr count = state.anyUndef addr count := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [MachState.anyUndef, List.any_eq_true, List.mem_range]
    exact exists_congr fun i => and_congr_right fun lt => by rw [marks i lt]
  simp [MachState.loadAt, loadWord, (SelTarget.access_of_regions regions _ _).1,
    SelTarget.readNat_congr bytes, undef]

/-- **A load of the bytes just stored reads the stored word, truncated.** -/
theorem loadAt_stored_same (state : MachState) {count addr : Nat} (value : BitVec 64)
    (writable : state.mem.writable addr count = true) :
    (stored state count addr value).loadAt count addr =
      some (some (BitVec.ofNat 64 (value.toNat % 256 ^ count))) := by
  rw [loadAt_eq (state := stored state count addr value) (SelTarget.readable_of_writable writable)
    (fun i lt => by simp [stored, MachState.markBytes]; omega)]
  simp [stored, readNat_writeNat]

/-- **A load of bytes apart from a store reads what it read before.** -/
theorem loadAt_stored_apart (state : MachState) {count addr : Nat} (value : BitVec 64)
    {at_ size : Nat} (apart : at_ + size ≤ addr ∨ addr + count ≤ at_) :
    (stored state count addr value).loadAt size at_ = state.loadAt size at_ :=
  loadAt_congr rfl (fun i lt => SelTarget.writeNat_bytes_apart _ _ (by omega))
    (fun i lt => by simp only [stored, MachState.markBytes, ite_eq_right_iff]; omega)

/-- The address of a word addressed from `rsp`, when it does not wrap. -/
theorem addr_rsp {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    {offset : Nat} (fits : rsp.toNat + offset < 2 ^ 64) :
    state.addr (slotMem offset) = some (rsp.toNat + offset) := by
  simp only [MachState.addr, slotMem, held, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq]
  rw [show BitVec.ofInt 64 (offset : Int) = BitVec.ofNat 64 offset from by
    apply BitVec.eq_of_toNat_eq; simp]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A frame word is the word of the operand `[rsp + offset]`. -/
theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) = state.load 8 (slotMem offset) := by
  cases held : state.regs .rsp with
  | none => simp [SelTarget.spotValue, target, held, MachState.load, MachState.addr, slotMem]
  | some rsp =>
    have ofInt : BitVec.ofInt 64 (offset : Int) = BitVec.ofNat 64 offset := by
      apply BitVec.eq_of_toNat_eq; simp
    simp only [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, target, held,
      Option.bind_some, MachState.load, MachState.addr, slotMem, ofInt, Option.bind_eq_bind,
      Option.pure_def]
    generalize (rsp + BitVec.ofNat 64 offset).toNat = addr
    simp only [MachState.loadAt, Option.bind_eq_bind, Option.pure_def]
    cases loadWord 64 state.mem 8 addr <;> rfl

/-! ## Moves -/

theorem ofNat_wordOf (value : Nat) : BitVec.ofNat 64 (Backend.wordOf value) = BitVec.ofNat 64 value := by
  apply BitVec.eq_of_toNat_eq; simp [Backend.wordOf]

/-- Moving a source into a register other than `rsp` leaves its word there and writes nothing
else. -/
theorem run_moveTo_reg (d : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : target.srcValue state src = some value) :
    ∃ next, run (moveTo (.reg d) src) state = some next ∧ next.regs d = some value ∧
      target.Writes ([d] : List Reg) [] state next := by
  have setReg := writes_rip (writes_setReg state d value) state.rip
  rcases src with (s | offset) | imm
  · by_cases same : d = s
    · subst same
      exact ⟨state, by simp [moveTo], held, (Writes.refl _).mono (by simp) (by simp)⟩
    · exact ⟨_, by simp_all [moveTo, execPlain, SelTarget.srcValue, SelTarget.spotValue, target],
        by simp [MachState.setReg], setReg⟩
  · have held' : state.load 8 (slotMem offset) = some value := (spotValue_slot state offset).symm.trans held
    exact ⟨_, by simp [moveTo, execPlain, held'], by simp [MachState.setReg], setReg⟩
  · simp only [SelTarget.srcValue, Option.some.injEq] at held; subst held
    exact ⟨{ state.setReg d (BitVec.ofNat 64 (Backend.wordOf imm)) with rip := state.rip },
      by simp [moveTo, execPlain], by simp [MachState.setReg, ofNat_wordOf],
      writes_rip (writes_setReg state d _) state.rip⟩

/-- Storing a register to a writable frame word leaves the register's word there and writes
nothing but the word. -/
theorem run_store {state : MachState} {offset a : Nat} {s : Reg} {value : BitVec 64}
    (addr : state.addr (slotMem offset) = some a) (writable : state.mem.writable a 8 = true)
    (held : state.regs s = some value) :
    ∃ next, run [.store64 (slotMem offset) s] state = some next ∧
      target.spotValue next (.slot offset) = some value ∧
      target.Writes ([] : List Reg) [a] state next := by
  refine ⟨{ stored state 8 a value with rip := state.rip }, ?_, ?_,
    writes_rip (writes_stored state a value) _⟩
  · simp [execPlain, held, MachState.store, addr, storeAt_some value writable]
  · have addr' : MachState.addr { stored state 8 a value with rip := state.rip } (slotMem offset) =
        some a := addr
    simp only [spotValue_slot, MachState.load, addr', Option.bind_eq_bind, Option.bind_some]
    rw [show MachState.loadAt { stored state 8 a value with rip := state.rip } 8 a =
      (stored state 8 a value).loadAt 8 a from rfl, loadAt_stored_same state value writable,
      ofNat_toNat_mod_eight]
    rfl

theorem rsp_not_r11 : Reg.rsp ∉ ([Reg.r11] : List Reg) := by decide

/-- **A move runs.** Moving a source to a register other than `rsp`, or to a writable frame word
that does not wrap, leaves the source's word there and writes nothing but the destination and,
for a word, `r11`. -/
theorem run_moveTo {state : MachState} {rsp : BitVec 64} (sp : state.regs .rsp = some rsp)
    (dst : Spot) (src : Src) {value : BitVec 64} (held : target.srcValue state src = some value)
    (ok : ∀ offset, dst = .slot offset →
      rsp.toNat + offset + 8 < 2 ^ 64 ∧ state.mem.writable (rsp.toNat + offset) 8 = true) :
    ∃ next, run (moveTo dst src) state = some next ∧ target.spotValue next dst = some value ∧
      ∃ regs : List Reg, target.Writes regs (target.spotWords rsp dst) state next ∧
        ∀ r ∈ regs, r ∈ target.spotRegs dst ∨ (r = .r11 ∧ ∃ offset, dst = .slot offset) := by
  cases dst with
  | reg d =>
    obtain ⟨next, ran, value, writes⟩ := run_moveTo_reg d src held
    exact ⟨next, ran, value, [d], writes, fun r hr => .inl hr⟩
  | slot offset =>
    obtain ⟨fits, writable⟩ := ok offset rfl
    have addr := addr_rsp sp (offset := offset) (by omega)
    -- through `r11`: load the source there, then store it
    have through : ∀ src' : Src, target.srcValue state src' = some value →
        moveTo (.slot offset) src' = moveTo (.reg .r11) src' ++ [.store64 (slotMem offset) .r11] →
        ∃ next, run (moveTo (.slot offset) src') state = some next ∧
          target.spotValue next (.slot offset) = some value ∧
          target.Writes ([.r11] : List Reg) [rsp.toNat + offset] state next := by
      intro src' held' split
      obtain ⟨loaded, runLoad, valueLoad, writesLoad⟩ := run_moveTo_reg .r11 src' held'
      obtain ⟨final, runStore, valueStore, writesStore⟩ := run_store (state := loaded)
        (offset := offset) (addr_rsp ((writesLoad.regs .rsp rsp_not_r11).trans sp) (by omega))
        ((SelTarget.access_of_regions writesLoad.regions _ _).2.trans writable) valueLoad
      exact ⟨final, by rw [split, run_append, runLoad, Option.bind_some, runStore],
        valueStore, writes_mono (writes_trans writesLoad writesStore) (by simp) (by simp)⟩
    rcases src with (s | offset') | imm
    · obtain ⟨next, ran, value', writes⟩ := run_store addr writable held
      exact ⟨next, ran, value', [], writes, fun r hr => by cases hr⟩
    · by_cases same : offset = offset'
      · subst same
        exact ⟨state, by simp [moveTo], held, [], (Writes.refl _).mono (by simp) (by simp),
          fun r hr => by cases hr⟩
      · obtain ⟨next, ran, value', writes⟩ := through _ held (by simp [moveTo, same])
        exact ⟨next, ran, value', _, writes, fun r hr => .inr ⟨List.mem_singleton.mp hr, offset, rfl⟩⟩
    · obtain ⟨next, ran, value', writes⟩ := through _ held (by simp [moveTo])
      exact ⟨next, ran, value', _, writes, fun r hr => .inr ⟨List.mem_singleton.mp hr, offset, rfl⟩⟩

end Millipede.X64.Sel
