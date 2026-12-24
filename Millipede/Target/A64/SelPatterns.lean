module

public import Millipede.Target.A64.SelectCorrect
public import Millipede.Backend.SelFixed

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

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)

/-! ## The target's view of the machine -/

/-- A move of the kit is AArch64's. -/
@[simp]
public theorem kit_moveTo : kit.moveTo = moveTo :=
  rfl

/-- Only a label is a label. -/
@[simp]
public theorem target_ctl_label (instr : Instr) (l : Nat) :
    target.ctl instr = .label l ↔ instr = .label l := by
  cases instr <;> simp only [target, reduceCtorEq, Backend.Ctl.label.injEq, Instr.label.injEq]

/-! ## Setting a register -/

namespace MachState

variable (state : MachState) (r : Reg) (value : BitVec 64)

/-- Setting a register sets it and keeps the rest of the state. -/
@[simp]
public theorem setReg_regs (other : Reg) :
    (state.setReg r value).regs other = if other = r then some value else state.regs other :=
  rfl

/-- Setting a register keeps this part of the state. -/
@[simp]
public theorem setReg_mem : (state.setReg r value).mem = state.mem :=
  rfl

/-- Setting a register keeps this part of the state. -/
@[simp]
public theorem setReg_flags : (state.setReg r value).flags = state.flags :=
  rfl

/-- Setting a register keeps this part of the state. -/
@[simp]
public theorem setReg_world : (state.setReg r value).world = state.world :=
  rfl

/-- Setting a register keeps this part of the state. -/
@[simp]
public theorem setReg_exitStatus : (state.setReg r value).exitStatus = state.exitStatus :=
  rfl

/-- Setting a register keeps this part of the state. -/
@[simp]
public theorem setReg_pc : (state.setReg r value).pc = state.pc :=
  rfl

/-- Setting a register twice sets it once. -/
@[simp]
public theorem setReg_setReg (first second : BitVec 64) :
    (state.setReg r first).setReg r second = state.setReg r second := by
  simp only [setReg]; congr 1; funext _; split <;> rfl

/-- Setting a register to its value changes nothing. -/
public theorem setReg_self {state : MachState} {r : Reg} {value : BitVec 64}
    (held : state.regs r = some value) : state.setReg r value = state := by
  simp only [setReg]; congr 1; funext _; split <;> simp_all

/-- An access through a register other than `sp` is at the register's value plus the offset. -/
public theorem addr_reg {state : MachState} {r : Reg} {value : BitVec 64} (notSp : r ≠ .sp)
    (held : state.regs r = some value) (offset : Nat) :
    state.addr r offset = some (value + BitVec.ofNat 64 offset).toNat := by simp [addr, held, notSp]

end MachState

variable {state : MachState} {base : BitVec 64} {size : Nat}

/-! ## Runs that write registers and words -/

/-- Straight code on AArch64 with what it writes. -/
public abbrev Runs :=
  target.Runs

/-- Setting a register writes it. -/
public theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes [r] [] state (state.setReg r value) :=
  ⟨⟨fun _ h => by simp_all, fun _ h => by
      simp only [MachState.setReg_regs]; split <;> simp_all, rfl, rfl⟩,
    fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- An instruction that sets a register other than `sp` runs straight and writes it. -/
public theorem Runs.setReg {instr : Instr} {state : MachState} {r : Reg} {value : BitVec 64}
    (plain : target.ctl instr = .plain)
    (ran : execBasic state state.pc instr = some (state.setReg r value)) (notSp : r ≠ .sp) :
    Runs [instr] [r] [] state (state.setReg r value) :=
  ⟨.cons _ _ _ _ _ plain ran (by simp [Ne.symm notSp]) (.nil _), writes_setReg state r value⟩

/-- Append a register-setting instruction to a straight run. -/
public theorem Runs.then_setReg {pre : List Instr} {regs : List Reg} {mid : MachState}
    (run : Runs pre regs [] state mid) {instr : Instr} {r : Reg} {value : BitVec 64}
    (plain : target.ctl instr = .plain)
    (ran : execBasic mid mid.pc instr = some (mid.setReg r value)) (notSp : r ≠ .sp) :
    Runs (pre ++ [instr]) (regs ++ [r]) [] state (mid.setReg r value) :=
  run.append (Runs.setReg plain ran notSp)

/-- A store instruction writes only the word at `addr`. -/
public theorem Runs.store {instr : Instr} {state : MachState} {addr count : Nat} {value : BitVec 64}
    {mem : Memory} (plain : target.ctl instr = .plain) (_ : count ≤ 8)
    (stored : storeWord state.mem count addr value = some mem)
    (ran : execBasic state state.pc instr = some { state with mem }) :
    Runs [instr] [] [addr] state { state with mem } := by
  obtain ⟨_, rfl⟩ := SelTarget.storeWord_some.mp stored
  exact
    ⟨.cons _ _ _ _ _ plain ran rfl (.nil _),
      ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ apart =>
        SelTarget.writeNat_bytes_apart _ _
          (by
            simp at apart; omega),
        rfl, fun _ _ => rfl⟩⟩

/-- `movImm` defines no label. -/
@[simp]
public theorem label_not_mem_movImm (dst : Reg) (value l : Nat) : Instr.label l ∉ movImm dst value := by
  simp [movImm]

/-! ## Constants -/

/-- A `movk` at a shift sets the 16 bits of a word there, over the bits of the word below. -/
private theorem movk_chunk (word shift : Nat) :
    (BitVec.ofNat 64 (word % 2 ^ (16 * shift)) &&& ~~~wideMask shift) |||
        BitVec.ofNat 64 (chunk word shift * 2 ^ (16 * shift)) =
      BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i lt
  simp only [wideMask, chunk, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one, lt]
  by_cases h1 : 16 * shift ≤ i <;> by_cases h2 : i - 16 * shift < 16 <;> simp [h1, h2] <;>
    first
    | omega
    | (congr 1; simp only [decide_eq_decide]; omega)

/-- The `movk`s from shift `shift` on build the bits of the word above those the register holds. -/
private theorem Runs.movks (dst : Reg) (word : Nat) (notSp : dst ≠ .sp) :
    ∀ (count shift : Nat) (state : MachState),
      state.regs dst = some (BitVec.ofNat 64 (word % 2 ^ (16 * shift))) →
        Runs
          (((List.range' shift count).filter (chunk word · != 0)).map fun shift =>
            .movk dst (chunk word shift) shift)
          [dst] [] state (state.setReg dst (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + count)))))
  | 0, _, state, held => by
    rw [Nat.add_zero, MachState.setReg_self held]; exact .nil (t := target) state
  | count + 1, shift, state, held => by
    rw [List.range'_succ, List.filter_cons, show shift + (count + 1) = shift + 1 + count by omega]
    by_cases zero : chunk word shift = 0
    · have same : word % 2 ^ (16 * (shift + 1)) = word % 2 ^ (16 * shift) := by
        rw [show 16 * (shift + 1) = 16 * shift + 16 by omega, Nat.pow_add, Nat.mod_mul];
        simp_all [chunk]
      simpa [zero] using
        Runs.movks dst word notSp count (shift + 1) state
          (by
            rw [same]; exact held)
    · simpa [zero] using
        ((Runs.setReg (instr := .movk dst (chunk word shift) shift) (state := state) (value :=
                  .ofNat 64 (word % 2 ^ (16 * (shift + 1)))) rfl
                  (by
                    simp [execBasic, held, movk_chunk]; rfl)
                  notSp).append
              (Runs.movks dst word notSp count (shift + 1) _ (by simp))).mono
          (by simp) (by simp)

/-- `movImm` puts the constant in the register. -/
public theorem Runs.movImm {dst : Reg} (notSp : dst ≠ .sp) (state : MachState) (value : Nat) :
    Runs (movImm dst value) [dst] [] state (state.setReg dst (BitVec.ofNat 64 value)) := by
  have run :=
    (Runs.setReg (instr := .movz dst (chunk (wordOf value) 0) 0) (state := state) rfl rfl
          notSp).append
      (Runs.movks dst (wordOf value) notSp 3 1 _ (by simp [chunk]))
  rw [A64.movImm, show [1, 2, 3] = List.range' 1 3 from rfl]
  simpa [wordOf,
    show BitVec.ofNat 64 (value % 2 ^ 64) = .ofNat 64 value from
        BitVec.eq_of_toNat_eq (by simp)] using
    run.mono (regs' := [dst]) (words' := []) (by simp) (by simp)

/-! ## Words of the frame -/

/-- A frame word reads as the eight bytes at `sp` plus its offset. -/
public theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) =
      (state.regs .sp).bind fun sp =>
        loadWord 64 state.mem 8 (sp + BitVec.ofNat 64 offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef]

/-- A load of a frame word through `sp` sets the register to the word. -/
public theorem Runs.ldrSlot (body : InBody target base size state) {dst : Reg} (notSp : dst ≠ .sp)
    {offset : Nat} {value : BitVec 64} (held : target.spotValue state (.slot offset) = some value) :
    Runs [.ldr .w8 dst .sp offset] [dst] [] state (state.setReg dst value) := by
  have sp : state.regs .sp = some base := body.sp; rw [spotValue_slot, sp] at held; simp at held
  exact
    Runs.setReg rfl
      (by
        simp [execBasic, MachState.load, MachState.addr, sp, body.aligned, Flat.Width.bytes, held];
        rfl)
      notSp

/-- The state after a store of a word to memory at an address. -/
@[expose] public def MachState.stored (state : MachState) (addr : Nat) (value : BitVec 64) : MachState :=
  { state with mem := state.mem.writeNat addr 8 value.toNat }

/-- A store of a register to a frame word through `sp` writes it, which then reads as the value. -/
public theorem Runs.strSlot (body : InBody target base size state) {src : Reg} {value : BitVec 64}
    (held : state.regs src = some value) {offset : Nat} (fits : offset + 8 ≤ size) :
    Runs [.str .w8 src .sp offset] [] [base.toNat + offset] state
        (state.stored (base.toNat + offset) value) ∧
      target.spotValue (state.stored (base.toNat + offset) value) (.slot offset) = some value := by
  have sp : state.regs .sp = some base := body.sp; have noWrap := body.noWrap
  have noWrap64 : base.toNat + size < 2 ^ 64 := by simpa using noWrap
  have writable : state.mem.writable (base.toNat + offset) 8 = true :=
    SelTarget.writable_sub body.writable (by omega) (by omega)
  have stored := (SelTarget.storeWord_some (value := value)).mpr ⟨writable, rfl⟩
  refine
    ⟨Runs.store rfl (by omega) stored
        (by
          simp [execBasic, MachState.store, MachState.addr, sp, body.aligned, Flat.Width.bytes,
            held, Nat.mod_eq_of_lt (show base.toNat + offset < 2 ^ 64 by omega), stored]),
      ?_⟩
  rw [SelTarget.spotValue_slot_at sp (fun _ => rfl) (by omega)];
  exact loadWord_writeNat writable value

/-- A move to a register other than `sp` sets it to the source's word. -/
public theorem Runs.moveToReg (body : InBody target base size state) {dst : Reg} (notSp : dst ≠ .sp)
    {src : Src} {value : BitVec 64} (held : target.srcValue state src = some value) :
    Runs (moveTo (.reg dst) src) [dst] [] state (state.setReg dst value) := by
  rcases src with (s | _) | imm
  · simp only [SelTarget.srcValue, SelTarget.spotValue] at held
    by_cases same : dst = s
    · subst same; simp only [moveTo, ite_true, MachState.setReg_self held];
      exact .nil (t := target) state
    · simpa [moveTo, same] using
        Runs.setReg (instr := .addImm dst s 0) rfl
          (by
            simp [execBasic, held]; rfl)
          notSp
  · exact Runs.ldrSlot body notSp held
  · cases held; exact Runs.movImm notSp state imm

/-- **A move puts its source's word in its destination**, writing nothing but the destination,
and `x17` for a destination in memory. -/
public theorem moveTo_runs :
    ∀ base size state dst src value,
      target.InBody base size state →
        target.DstOk size dst →
        target.srcValue state src = some value →
        ∃ next,
          target.Straight (target.kit.moveTo dst src) state next ∧
            target.spotValue next dst = some value ∧
            ∃ regs,
              target.Writes regs (target.spotWords base dst) state next ∧
                ∀ r ∈ regs,
                  r ∈ target.spotRegs dst ∨
                    (r = target.kit.moveScratch ∧ ∃ offset, dst = .slot offset) ∨
                    (r ∈ target.kit.conv.scratch ∧
                      r ≠ target.kit.temp ∧ r ≠ target.kit.moveScratch) := by
  intro base size state dst src value body ok held
  rcases dst with d | offset
  · have run :=
      Runs.moveToReg body (dst := d)
        (by
          rintro rfl; rcases ok with ok | ok <;> simp [kit, moves, regConv, scratch0] at ok)
        held
    exact ⟨_, run.1, by simp [SelTarget.spotValue], [d], run.2, by simp [SelTarget.spotRegs]⟩
  suffices
    ∃ next,
      Runs (moveTo (.slot offset) src) [.x17] [base.toNat + offset] state next ∧
        target.spotValue next (.slot offset) = some value
    from this.elim fun next h => ⟨next, h.1.1, h.2, _, h.1.2, by simp [kit, moves, scratch1]⟩
  have via {pre : List Instr} {s : Reg} {mid : MachState} (first : Runs pre [.x17] [] state mid)
    (held' : mid.regs s = some value) :
    ∃ next,
      Runs (pre ++ [.str .w8 s .sp offset]) [.x17] [base.toNat + offset] state next ∧
        target.spotValue next (.slot offset) = some value :=
    let st := Runs.strSlot (body.of_writes first.2 first.1.sp) held' ok
    ⟨_, (first.append st.1).mono (by simp) (by simp), st.2⟩
  rcases src with (s | from_) | imm
  · simpa [moveTo] using via (.nil (t := target) state) held
  · by_cases same : offset = from_
    · subst same;
      exact
        ⟨state, by
          simp only [moveTo, ite_true]; exact .nil (t := target) state, held⟩
    · simpa [moveTo, same, scratch1] using via (Runs.ldrSlot body (by decide) held) (by simp)
  · cases held; exact via (Runs.movImm (by decide) state imm) (by simp)

/-- Every instruction of a move is plain. -/
public theorem moveTo_plain (dst : Spot) (src : Src) : ∀ instr ∈ moveTo dst src, ∀ l, instr ≠ .label l :=
  fun instr mem l e => by
  subst e;
  rcases dst with d | o <;> rcases src with (s | o') | imm <;> simp only [moveTo] at mem <;>
    (try split at mem) <;>
    simp at mem

/-- A move defines no label. -/
public theorem moveTo_noLabels : ∀ dst src, target.NoLabels (target.kit.moveTo dst src) :=
  fun dst src instr mem l h => moveTo_plain dst src instr mem l ((target_ctl_label instr l).mp h)

end Millipede.A64
