module

public import Millipede.Target.A64.SelectCorrect
public import Millipede.Backend.SelMoves

/-!
# What one AArch64 instruction does, and the moves

The lemmas of this file say what the instructions of AArch64 selection do on the model, as
`Backend.SelTarget.Straight` runs that write registers and frame words, and they prove the move
patterns: `moveTo_runs` and `moveTo_noLabels`. `Runs` pairs a straight run with what it writes,
and `Runs.setReg` runs an instruction that sets one register. A frame word is read and written
through `sp`, which `InBody` gives as a multiple of 16, so `Runs.ldrSlot` and `Runs.strSlot` run
them. A constant is built by `movImm`, whose `movk`s each set 16 bits, `movk_chunk`, so
`Runs.movImm` leaves the constant in the register.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)


/-! ## The target's view of the machine -/

@[simp] theorem target_regs (state : MachState) : target.regs state = state.regs := rfl
@[simp] theorem target_mem (state : MachState) : target.mem state = state.mem := rfl
@[simp] theorem target_undef (state : MachState) (a : Nat) : target.undef state a = false := rfl
@[simp] theorem target_world (state : MachState) : target.world state = state.world := rfl
@[simp] theorem target_exitStatus (state : MachState) :
    target.exitStatus state = state.exitStatus := rfl
@[simp] theorem target_sp : target.sp = Reg.sp := rfl
@[simp] theorem target_fp : target.fp = Reg.x29 := rfl
@[simp] theorem target_retBytes : target.retBytes = 0 := rfl
@[simp] theorem target_kit : target.kit = kit := rfl
@[simp] theorem kit_moveTo : kit.moveTo = moveTo := rfl
@[simp] theorem target_exec (state : MachState) (instr : Instr) :
    target.exec state instr = execBasic state state.pc instr := rfl

/-- Only a label is a label. -/
@[simp] theorem target_ctl_label (instr : Instr) (l : Nat) :
    target.ctl instr = .label l ↔ instr = .label l := by
  cases instr <;> simp [target]

/-! ## Setting a register -/

namespace MachState

@[simp] theorem setReg_regs (state : MachState) (r : Reg) (value : BitVec 64) (other : Reg) :
    (state.setReg r value).regs other = if other = r then some value else state.regs other := rfl
@[simp] theorem setReg_mem (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).mem = state.mem := rfl
@[simp] theorem setReg_flags (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).flags = state.flags := rfl
@[simp] theorem setReg_world (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).world = state.world := rfl
@[simp] theorem setReg_exitStatus (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).exitStatus = state.exitStatus := rfl
@[simp] theorem setReg_pc (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).pc = state.pc := rfl

/-- Setting a register twice sets it once. -/
@[simp] theorem setReg_setReg (state : MachState) (r : Reg) (first second : BitVec 64) :
    (state.setReg r first).setReg r second = state.setReg r second := by
  simp only [setReg]; congr 1; funext other; split <;> rfl

/-- Setting a register to its value changes nothing. -/
theorem setReg_self {state : MachState} {r : Reg} {value : BitVec 64}
    (held : state.regs r = some value) : state.setReg r value = state := by
  simp only [setReg]; congr 1; funext other; split <;> simp_all

/-- An access through a register other than `sp` is at the register's value plus the offset. -/
theorem addr_reg {state : MachState} {r : Reg} {value : BitVec 64} (notSp : r ≠ .sp)
    (held : state.regs r = some value) (offset : Nat) :
    state.addr r offset = some (value + BitVec.ofNat 64 offset).toNat := by
  simp [addr, held, notSp]

/-- An access through `sp` at a multiple of 16 is at `sp` plus the offset. -/
theorem addr_sp {state : MachState} {base : BitVec 64} (held : state.regs .sp = some base)
    (aligned : base.toNat % 16 = 0) (offset : Nat) :
    state.addr .sp offset = some (base + BitVec.ofNat 64 offset).toNat := by
  simp [addr, held, aligned]

end MachState

/-! ## Runs that write registers and words -/

/-- Straight code from `state` to `next` that writes the registers `regs` and the words at
`words`. This is proof-only evidence. -/
def Runs (code : List Instr) (regs : List Reg) (words : List Nat) (state next : MachState) : Prop :=
  target.Straight code state next ∧ target.Writes regs words state next

/-- No code writes nothing. -/
theorem Runs.nil (state : MachState) (regs : List Reg) (words : List Nat) :
    Runs [] regs words state state :=
  ⟨.nil _, (SelTarget.Writes.refl (t := target) state).mono (by simp) (by simp)⟩

/-- Two runs one after the other write what each writes. -/
theorem Runs.append {first second : List Instr} {regs regs' : List Reg} {words words' : List Nat}
    {state middle next : MachState} (one : Runs first regs words state middle)
    (two : Runs second regs' words' middle next) :
    Runs (first ++ second) (regs ++ regs') (words ++ words') state next :=
  ⟨one.1.append two.1, one.2.trans two.2⟩

/-- A run may be said to write more. -/
theorem Runs.mono {code : List Instr} {regs regs' : List Reg} {words words' : List Nat}
    {state next : MachState} (run : Runs code regs words state next) (subRegs : ∀ r ∈ regs, r ∈ regs')
    (subWords : ∀ w ∈ words, w ∈ words') : Runs code regs' words' state next :=
  ⟨run.1, run.2.mono subRegs subWords⟩

/-- Setting a register writes it. -/
theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes [r] [] state (state.setReg r value) :=
  ⟨⟨fun other h => by simp_all, fun other h => by simp only [target_regs, MachState.setReg_regs]; split <;> simp_all,
    rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- An instruction that sets a register other than `sp` runs straight and writes it. -/
theorem Runs.setReg {instr : Instr} {state : MachState} {r : Reg} {value : BitVec 64}
    (plain : target.ctl instr = .plain) (ran : execBasic state state.pc instr = some (state.setReg r value))
    (notSp : r ≠ .sp) : Runs [instr] [r] [] state (state.setReg r value) :=
  ⟨.cons _ _ _ _ _ plain ran (by simp [Ne.symm notSp]) (.nil _), writes_setReg state r value⟩

/-! ## Constants -/

/-- A `movk` at a shift sets the 16 bits of a word there, over the bits of the word below. -/
theorem movk_chunk (word shift : Nat) :
    (BitVec.ofNat 64 (word % 2 ^ (16 * shift)) &&& ~~~wideMask shift) |||
      BitVec.ofNat 64 (chunk word shift * 2 ^ (16 * shift)) =
    BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1))) := by
  -- bit by bit: below the shift the word's bits stay, at the shift the chunk's bits arrive
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [wideMask, chunk, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one, lt]
  by_cases h1 : 16 * shift ≤ i <;> by_cases h2 : i - 16 * shift < 16 <;> simp [h1, h2]
  all_goals first | omega | (congr 1; simp only [decide_eq_decide]; omega)

/-- A chunk of zero adds nothing to the bits below it. -/
theorem mod_of_chunk_zero {word shift : Nat} (zero : chunk word shift = 0) :
    word % 2 ^ (16 * (shift + 1)) = word % 2 ^ (16 * shift) := by
  rw [show 16 * (shift + 1) = 16 * shift + 16 by omega, Nat.pow_add, Nat.mod_mul]
  simp only [chunk] at zero; simp [zero]

/-- The `movk`s of the shifts from `shift` on build the bits of the word above those the register
holds. -/
theorem Runs.movks (dst : Reg) (word : Nat) (notSp : dst ≠ .sp) : ∀ (count shift : Nat)
    (state : MachState), state.regs dst = some (BitVec.ofNat 64 (word % 2 ^ (16 * shift))) →
    Runs (((List.range' shift count).filter (chunk word · != 0)).map
        fun shift => .movk dst (chunk word shift) shift) [dst] [] state
      (state.setReg dst (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + count)))))
  | 0, shift, state, held => by
    rw [Nat.add_zero, MachState.setReg_self held]; exact Runs.nil state _ _
  | count + 1, shift, state, held => by
    rw [List.range'_succ, List.filter_cons]
    by_cases zero : chunk word shift = 0
    · rw [← mod_of_chunk_zero zero] at held
      simpa [zero, Nat.add_assoc, Nat.add_comm 1 count] using Runs.movks dst word notSp count (shift + 1) state held
    · have first := Runs.setReg (instr := .movk dst (chunk word shift) shift) (state := state)
        (value := BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1)))) rfl
        (by simp [execBasic, held, movk_chunk]; rfl) notSp
      have rest := Runs.movks dst word notSp count (shift + 1)
        (state.setReg dst (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1))))) (by simp)
      simpa [zero, Nat.add_assoc, Nat.add_comm 1 count] using (first.append rest).mono (by simp) (by simp)

/-- `movImm` puts the constant in the register. -/
theorem Runs.movImm {dst : Reg} (notSp : dst ≠ .sp) (state : MachState) (value : Nat) :
    Runs (movImm dst value) [dst] [] state (state.setReg dst (BitVec.ofNat 64 value)) := by
  have first := Runs.setReg (instr := .movz dst (chunk (wordOf value) 0) 0) (state := state) rfl
    rfl notSp
  have rest := Runs.movks dst (wordOf value) notSp 3 1
    (state.setReg dst (BitVec.ofNat 64 (chunk (wordOf value) 0 * 2 ^ (16 * 0)))) (by simp [chunk])
  have value : BitVec.ofNat 64 (wordOf value % 2 ^ (16 * (1 + 3))) = BitVec.ofNat 64 value := by
    exact BitVec.eq_of_toNat_eq (by simp [wordOf])
  rw [A64.movImm, show [1, 2, 3] = List.range' 1 3 from rfl]
  simpa [value] using (first.append rest).mono (by simp) (by simp)

/-! ## Words of the frame -/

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

/-- A word written to memory reads back. -/
theorem loadWord_writeNat {mem : Memory} {addr : Nat} (writable : mem.writable addr 8 = true)
    (value : BitVec 64) : loadWord 64 (mem.writeNat addr 8 value.toNat) 8 addr = some value := by
  have readable : (mem.writeNat addr 8 value.toNat).readable addr 8 = true :=
    SelTarget.readable_of_writable writable
  have read : (mem.writeNat addr 8 value.toNat).readNat addr 8 = value.toNat := by
    rw [readNat_of_bytes _ addr 8 value.toNat fun i lt => by rw [SelTarget.writeNat_bytes]; simp [lt]]
    exact Nat.mod_eq_of_lt (by have := value.isLt; simpa using this)
  simp [loadWord, readable, read]

/-- A frame word reads as the eight bytes at `sp` plus its offset. -/
theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) =
      (state.regs .sp).bind fun sp => loadWord 64 state.mem 8 (sp + BitVec.ofNat 64 offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef]

/-- A frame word inside the address space reads as the eight bytes at `sp` plus its offset. -/
theorem spotValue_slot_at {state : MachState} {base : BitVec 64} (held : state.regs .sp = some base)
    {offset : Nat} (fits : base.toNat + offset < 2 ^ 64) :
    target.spotValue state (.slot offset) = loadWord 64 state.mem 8 (base.toNat + offset) := by
  rw [spotValue_slot, held, Option.bind_some, SelTarget.wordAt_addr base fits]

/-- A load of a frame word through `sp` sets the register to the word. -/
theorem Runs.ldrSlot {state : MachState} {base : BitVec 64} {size : Nat}
    (body : InBody target base size state) {dst : Reg} (notSp : dst ≠ .sp) {offset : Nat}
    {value : BitVec 64} (held : target.spotValue state (.slot offset) = some value) :
    Runs [.ldr .w8 dst .sp offset] [dst] [] state (state.setReg dst value) := by
  rw [spotValue_slot, show state.regs .sp = some base from body.sp] at held
  simp at held
  exact Runs.setReg rfl (by
    simp [execBasic, MachState.load, MachState.addr_sp body.sp body.aligned, Flat.Width.bytes,
      held]; rfl) notSp

/-- The state after a store of a word to memory at an address. -/
def MachState.stored (state : MachState) (addr : Nat) (value : BitVec 64) : MachState :=
  { state with mem := state.mem.writeNat addr 8 value.toNat }

/-- A store of a register to a frame word through `sp` writes the word, which then reads as the
register's value. -/
theorem Runs.strSlot {state : MachState} {base : BitVec 64} {size : Nat}
    (body : InBody target base size state) {src : Reg} {value : BitVec 64}
    (held : state.regs src = some value) {offset : Nat} (fits : offset + 8 ≤ size) :
    Runs [.str .w8 src .sp offset] [] [base.toNat + offset] state
        (state.stored (base.toNat + offset) value) ∧
      target.spotValue (state.stored (base.toNat + offset) value) (.slot offset) = some value := by
  have noWrap := body.noWrap
  have at_ : (base + BitVec.ofNat 64 offset).toNat = base.toNat + offset :=
    SelTarget.wordAt_addr base (by omega)
  have writable : state.mem.writable (base.toNat + offset) 8 = true :=
    SelTarget.writable_sub body.writable (by omega) (by omega)
  refine ⟨⟨.cons _ _ _ (state.stored (base.toNat + offset) value) _ rfl ?_ rfl (.nil _), ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩,
    fun a apart => SelTarget.writeNat_bytes_apart _ _ (by simp at apart; omega), rfl,
    fun _ _ => rfl⟩⟩, ?_⟩
  · simp [execBasic, MachState.store, MachState.addr_sp body.sp body.aligned, Flat.Width.bytes,
      held, at_, storeWord, writable]; rfl
  · rw [spotValue_slot_at (state := state.stored _ value) body.sp (by omega)]
    exact loadWord_writeNat writable value

/-- A move to a register other than `sp` sets it to the source's word. -/
theorem Runs.moveToReg {state : MachState} {base : BitVec 64} {size : Nat}
    (body : InBody target base size state) {dst : Reg} (notSp : dst ≠ .sp) {src : Src}
    {value : BitVec 64} (held : target.srcValue state src = some value) :
    Runs (moveTo (.reg dst) src) [dst] [] state (state.setReg dst value) := by
  rcases src with (s | offset) | imm
  · by_cases same : dst = s
    · subst same
      simp only [SelTarget.srcValue, SelTarget.spotValue] at held
      simpa [moveTo, MachState.setReg_self held] using Runs.nil state [dst] []
    · simp only [SelTarget.srcValue, SelTarget.spotValue] at held
      simpa [moveTo, same] using Runs.setReg (instr := .addImm dst s 0) (state := state)
        (value := value) rfl (by simp [execBasic, held]; rfl) notSp
  · exact Runs.ldrSlot body notSp held
  · cases held; exact Runs.movImm notSp state imm

/-- A move to a frame word writes it, through `x17` when the source is not a register. -/
theorem Runs.moveToSlot {state : MachState} {base : BitVec 64} {size : Nat}
    (body : InBody target base size state) {offset : Nat} (fits : offset + 8 ≤ size) {src : Src}
    {value : BitVec 64} (held : target.srcValue state src = some value) :
    ∃ next, Runs (moveTo (.slot offset) src) [.x17] [base.toNat + offset] state next ∧
      target.spotValue next (.slot offset) = some value := by
  -- a source not in a register goes to `x17` first, which the store then writes
  have viaX17 : ∀ pre, Runs pre [.x17] [] state (state.setReg .x17 value) →
      ∃ next, Runs (pre ++ [.str .w8 .x17 .sp offset]) [.x17] [base.toNat + offset] state next ∧
        target.spotValue next (.slot offset) = some value := fun pre first => by
    have := Runs.strSlot (body.of_writes first.2 first.1.sp) (src := .x17) (value := value)
      (by simp) fits
    exact ⟨_, (first.append this.1).mono (by simp) (by simp), this.2⟩
  rcases src with (s | from_) | imm
  · exact ⟨_, (Runs.strSlot body held fits).1.mono (by simp) (by simp), (Runs.strSlot body held fits).2⟩
  · by_cases same : offset = from_
    · subst same; exact ⟨state, by simpa [moveTo] using Runs.nil state _ _, held⟩
    · simpa [moveTo, same, scratch1] using viaX17 _ (Runs.ldrSlot body (by decide) held)
  · cases held; exact viaX17 _ (Runs.movImm (by decide) state imm)

/-- **A move puts its source's word in its destination**, writing nothing but the destination,
and `x17` for a destination in memory. -/
theorem moveTo_runs : ∀ base size state dst src value, target.InBody base size state →
    target.DstOk size dst → target.srcValue state src = some value →
    ∃ next, target.Straight (target.kit.moveTo dst src) state next ∧
      target.spotValue next dst = some value ∧
      ∃ regs, target.Writes regs (target.spotWords base dst) state next ∧
        ∀ r ∈ regs, r ∈ target.spotRegs dst ∨
          (r = target.kit.moveScratch ∧ ∃ offset, dst = .slot offset) ∨
          (r ∈ target.kit.conv.scratch ∧ r ≠ target.kit.temp ∧ r ≠ target.kit.moveScratch) := by
  intro base size state dst src value body ok held
  cases dst with
  | reg d =>
    have notSp : d ≠ .sp := by
      rcases ok with ok | rfl
      · intro e; subst e; simp [kit, moves, regConv] at ok
      · decide
    exact ⟨_, (Runs.moveToReg body notSp held).1, by simp [SelTarget.spotValue], [d], (Runs.moveToReg body notSp held).2,
      by simp [SelTarget.spotRegs]⟩
  | slot offset =>
    obtain ⟨next, run, value⟩ := Runs.moveToSlot body ok held
    exact ⟨next, run.1, value, _, run.2, by simp [kit, moves, scratch1, SelTarget.spotWords]⟩

/-- Every instruction of a move is plain. -/
theorem moveTo_plain (dst : Spot) (src : Src) : ∀ instr ∈ moveTo dst src, ∀ l, instr ≠ .label l := by
  intro instr mem l e
  subst e
  rcases dst with d | o <;> rcases src with (s | o') | imm <;> simp only [moveTo] at mem <;>
    (try split at mem) <;> simp [A64.movImm] at mem

/-- A move defines no label. -/
theorem moveTo_noLabels : ∀ dst src, target.NoLabels (target.kit.moveTo dst src) :=
  fun dst src instr mem l h => moveTo_plain dst src instr mem l ((target_ctl_label instr l).mp h)

end Millipede.A64
