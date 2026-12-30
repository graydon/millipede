module

public import Millipede.Target.A64.SelectCorrect
public import Millipede.Backend.FixedAsmRuns

/-!
# What one AArch64 instruction does, the moves, and the load-store interface

This module proves single-instruction `Runs` constructors (`Runs.setReg`, `Runs.then_setReg`,
`Runs.store`), constant materialization (`Runs.movImm`), frame-slot loads and stores
(`Runs.ldrSlot`, `Runs.strSlot`), word moves (`Runs.moveToReg`, `moveTo_runs`, `moveTo_noLabels`),
and instantiates `Backend.RiscSel` as `riscSel` for all AArch64 body patterns.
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

/-- Setting a register sets it and keeps the rest of the state. -/
@[simp]
public theorem setReg_regs (state : MachState) (r : Reg) (value : BitVec 64) (other : Reg) :
    (state.setReg r value).regs other = if other = r then some value else state.regs other :=
  rfl

/-- Setting a register keeps memory unchanged. -/
@[simp]
public theorem setReg_mem (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).mem = state.mem :=
  rfl

/-- Setting a register keeps flags unchanged. -/
@[simp]
public theorem setReg_flags (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).flags = state.flags :=
  rfl

/-- Setting a register keeps the event world unchanged. -/
@[simp]
public theorem setReg_world (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).world = state.world :=
  rfl

/-- Setting a register keeps the exit status unchanged. -/
@[simp]
public theorem setReg_exitStatus (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).exitStatus = state.exitStatus :=
  rfl

/-- Setting a register keeps the program counter unchanged. -/
@[simp]
public theorem setReg_pc (state : MachState) (r : Reg) (value : BitVec 64) :
    (state.setReg r value).pc = state.pc :=
  rfl

/-- Setting a register twice sets it once. -/
@[simp]
public theorem setReg_setReg (state : MachState) (r : Reg) (first second : BitVec 64) :
    (state.setReg r first).setReg r second = state.setReg r second := by
  simp only [setReg]
  congr 1
  funext _
  split <;> rfl

/-- Setting a register to its value changes nothing. -/
public theorem setReg_self {state : MachState} {r : Reg} {value : BitVec 64}
    (held : state.regs r = some value) : state.setReg r value = state := by
  simp only [setReg]
  congr 1
  funext _
  split <;> simp_all

/-- An access through a register other than `sp` is at the register's value plus the offset. -/
public theorem addr_reg {state : MachState} {r : Reg} {value : BitVec 64} (notSp : r ≠ .sp)
    (held : state.regs r = some value) (offset : Nat) :
    state.addr r offset = some (value + BitVec.ofNat 64 offset).toNat := by simp [addr, held, notSp]

end MachState

/-! ## Runs that write registers and words -/

/-- Straight code on AArch64 with what it writes. -/
public abbrev Runs :=
  target.Runs

/-- Parameters for a single plain instruction that writes one register. This is data. -/
public structure RegUpdate where
  /-- the plain instruction being executed -/
  instr : Instr
  /-- the register written by the instruction -/
  reg : Reg
  /-- the 64-bit word written to `reg` -/
  value : BitVec 64

/-- Evidence that `u.instr` is a plain instruction that writes `u.value` to `u.reg ≠ .sp` from
`state`. This is proof-only evidence. -/
public structure SetRegStep (u : RegUpdate) (state : MachState) : Prop where
  /-- the instruction is plain -/
  plain : target.ctl u.instr = .plain
  /-- executing `u.instr` sets `u.reg` to `u.value` -/
  ran : execBasic state state.pc u.instr = some (state.setReg u.reg u.value)
  /-- the written register is not `sp` -/
  notSp : u.reg ≠ .sp

/-- Setting a register writes it. -/
public theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes [r] [] state (state.setReg r value) :=
  ⟨⟨fun _ h => by simp_all, fun _ h => by
      simp only [MachState.setReg_regs]
      split <;> simp_all, rfl, rfl⟩,
    fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- An instruction that sets a register other than `sp` runs straight and writes it. -/
public theorem Runs.setReg {u : RegUpdate} {state : MachState} (step : SetRegStep u state) :
    Runs [u.instr] [u.reg] [] state (state.setReg u.reg u.value) :=
  ⟨SelTarget.Straight.cons (t := target) u.instr [] state (state.setReg u.reg u.value)
      (state.setReg u.reg u.value) step.plain step.ran
      (by simp [target, MachState.setReg, Ne.symm step.notSp]) (.nil _),
    writes_setReg state u.reg u.value⟩

/-- A straight run followed by a register-setting instruction extends the run with that register. -/
public theorem Runs.then_setReg {pre : List Instr} {regs : List Reg} {state mid : MachState}
    {u : RegUpdate} (run : Runs pre regs [] state mid) (step : SetRegStep u mid) :
    Runs (pre ++ [u.instr]) (regs ++ [u.reg]) [] state (mid.setReg u.reg u.value) :=
  run.append (Runs.setReg step)

/-- A store instruction writes only the word at `addr`. -/
public theorem Runs.store {state : MachState} {instr : Instr} {addr count : Nat} {value : BitVec 64}
    {mem : Memory} :
    target.ctl instr = .plain →
      count ≤ 8 →
      storeWord state.mem count addr value = some mem →
      execBasic state state.pc instr = some { state with mem } →
      Runs [instr] [] [addr] state { state with mem } := by
  intro plain widthLe stored ran
  obtain ⟨_, hmem⟩ := SelTarget.storeWord_some.mp stored
  exact
    ⟨SelTarget.Straight.cons (t := target) instr [] state { state with mem } { state with mem }
        plain ran rfl (.nil _),
      ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ apart => by
        dsimp only [target]
        rw [hmem]
        exact
          SelTarget.writeNat_bytes_apart _ _
            (by
              simp at apart
              omega),
        by
        dsimp only [target]
        rw [hmem]
        rfl, fun _ _ => rfl⟩⟩

/-- `movImm` defines no label. -/
@[simp]
public theorem label_not_mem_movImm (dst : Reg) (value l : Nat) :
    Instr.label l ∉ movImm dst value := by simp [movImm]

/-! ## Constants -/

/-- A `movk` at a shift sets the 16 bits of a word there, over the bits of the word below. -/
private theorem movk_chunk (word shift : Nat) :
    (BitVec.ofNat 64 (word % 2 ^ (16 * shift)) &&& ~~~wideMask shift) |||
        BitVec.ofNat 64 (chunk word shift * 2 ^ (16 * shift)) =
      BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [wideMask, chunk, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one, lt]
  by_cases h1 : 16 * shift ≤ i <;> by_cases h2 : i - 16 * shift < 16 <;> simp [h1, h2] <;>
    first
    | omega
    | ( congr 1
        simp only [decide_eq_decide]
        omega)

/-- The `movk`s from shift `shift` on build the bits of the word above those the register holds. -/
private theorem Runs.movks (dst : Reg) (word : Nat) (notSp : dst ≠ .sp) :
    ∀ (count shift : Nat) (state : MachState),
      state.regs dst = some (BitVec.ofNat 64 (word % 2 ^ (16 * shift))) →
        Runs
          (((List.range' shift count).filter (chunk word · != 0)).map fun shift =>
            .movk dst (chunk word shift) shift)
          [dst] [] state (state.setReg dst (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + count)))))
  | 0, _, state, held => by
    rw [Nat.add_zero, MachState.setReg_self held]
    exact .nil (t := target) state
  | count + 1, shift, state, held => by
    rw [List.range'_succ, List.filter_cons, show shift + (count + 1) = shift + 1 + count by omega]
    by_cases zero : chunk word shift = 0
    · have same : word % 2 ^ (16 * (shift + 1)) = word % 2 ^ (16 * shift) := by
        rw [show 16 * (shift + 1) = 16 * shift + 16 by omega, Nat.pow_add, Nat.mod_mul]
        simp_all [chunk]
      have held' : state.regs dst = some (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1)))) := by
        rw [same]
        exact held
      simpa [zero] using Runs.movks dst word notSp count (shift + 1) state held'
    · have stepRan :
        execBasic state state.pc (.movk dst (chunk word shift) shift) =
          some (state.setReg dst (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1))))) := by
        simp [execBasic, held, movk_chunk]
        rfl
      have first :
        Runs [.movk dst (chunk word shift) shift] [dst] [] state
          (state.setReg dst (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1))))) :=
        Runs.setReg (u :=
          ⟨.movk dst (chunk word shift) shift, dst, .ofNat 64 (word % 2 ^ (16 * (shift + 1)))⟩)
          ⟨rfl, stepRan, notSp⟩
      have rest :=
        Runs.movks dst word notSp count (shift + 1)
          (state.setReg dst (BitVec.ofNat 64 (word % 2 ^ (16 * (shift + 1))))) (by simp)
      have both := (first.append rest).mono (regs' := [dst]) (words' := []) (by simp) (by simp)
      simpa [zero] using both

/-- `movImm` puts the constant in the register. -/
public theorem Runs.movImm {dst : Reg} (notSp : dst ≠ .sp) (state : MachState) (value : Nat) :
    Runs (movImm dst value) [dst] [] state (state.setReg dst (BitVec.ofNat 64 value)) := by
  have first :=
    Runs.setReg (u :=
      ⟨.movz dst (chunk (wordOf value) 0) 0, dst, BitVec.ofNat 64 (chunk (wordOf value) 0)⟩)
      (state := state)
      ⟨rfl, by
        simp [execBasic]
        rfl, notSp⟩
  have run := first.append (Runs.movks dst (wordOf value) notSp 3 1 _ (by simp [chunk]))
  rw [A64.movImm, show [1, 2, 3] = List.range' 1 3 from rfl]
  simpa [wordOf,
    show BitVec.ofNat 64 (value % 2 ^ 64) = .ofNat 64 value from
        BitVec.eq_of_toNat_eq (by simp)] using
    run.mono (regs' := [dst]) (words' := []) (by simp) (by simp)

/-! ## Words of the frame and moves -/

/-- A frame word reads as the eight bytes at `sp` plus its offset. -/
public theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) =
      (state.regs .sp).bind fun sp =>
        loadWord 64 state.mem 8 (sp + BitVec.ofNat 64 offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef]

/-- A load of a frame word through `sp` sets the register to the word. -/
public theorem Runs.ldrSlot {base : BitVec 64} {size : Nat} {state : MachState}
    (body : InBody target base size state) :
    ∀ {dst : Reg} {offset : Nat} {value : BitVec 64},
      dst ≠ .sp →
        target.spotValue state (.slot offset) = some value →
        Runs [.ldr .w8 dst .sp offset] [dst] [] state (state.setReg dst value) := by
  intro dst offset value notSp held
  have sp : state.regs .sp = some base := body.sp
  rw [spotValue_slot, sp] at held
  simp at held
  have ran :
    execBasic state state.pc (.ldr .w8 dst .sp offset) = some (state.setReg dst value) := by
    simp [execBasic, MachState.load, MachState.addr, sp, body.aligned, Flat.Width.bytes, held]
    rfl
  exact Runs.setReg (u := ⟨.ldr .w8 dst .sp offset, dst, value⟩) ⟨rfl, ran, notSp⟩

/-- The state after a store of a word to memory at an address. -/
@[expose]
public def MachState.stored (state : MachState) (addr : Nat) (value : BitVec 64) : MachState :=
  { state with mem := state.mem.writeNat addr 8 value.toNat }

/-- A store of a register to a frame word through `sp` writes it, which then reads as the value. -/
public theorem Runs.strSlot {base : BitVec 64} {size : Nat} {state : MachState}
    (body : InBody target base size state) :
    ∀ {src : Reg} {offset : Nat} {value : BitVec 64},
      state.regs src = some value →
        offset + 8 ≤ size →
        Runs [.str .w8 src .sp offset] [] [base.toNat + offset] state
            (state.stored (base.toNat + offset) value) ∧
          target.spotValue (state.stored (base.toNat + offset) value) (.slot offset) =
            some value := by
  intro src offset value held fits
  have sp : state.regs .sp = some base := body.sp
  have noWrap64 : base.toNat + size < 2 ^ 64 := by simpa using body.noWrap
  have writable : state.mem.writable (base.toNat + offset) 8 = true :=
    SelTarget.writable_sub body.writable (by omega) (by omega)
  have stored := (SelTarget.storeWord_some (value := value)).mpr ⟨writable, rfl⟩
  have ran :
    execBasic state state.pc (.str .w8 src .sp offset) =
      some { state with mem := state.mem.writeNat (base.toNat + offset) 8 value.toNat } := by
    simp [execBasic, MachState.store, MachState.addr, sp, body.aligned, Flat.Width.bytes, held,
      Nat.mod_eq_of_lt (show base.toNat + offset < 2 ^ 64 by omega), stored]
  refine ⟨Runs.store rfl (Nat.le_refl 8) stored ran, ?_⟩
  rw [SelTarget.spotValue_slot_at
      ⟨sp, fun _ => rfl, by simpa [target] using show base.toNat + offset < 2 ^ 64 by omega⟩]
  exact loadWord_writeNat writable value

/-- A move to a register other than `sp` sets it to the source's word. -/
public theorem Runs.moveToReg {base : BitVec 64} {size : Nat} {state : MachState}
    (body : InBody target base size state) :
    ∀ {dst : Reg} {src : Src} {value : BitVec 64},
      dst ≠ .sp →
        target.srcValue state src = some value →
        Runs (moveTo (.reg dst) src) [dst] [] state (state.setReg dst value) := by
  intro dst src value notSp held
  rcases src with (s | off) | imm
  · simp only [SelTarget.srcValue, SelTarget.spotValue] at held
    by_cases same : dst = s
    · subst same
      simp only [moveTo, ite_true, MachState.setReg_self held]
      exact .nil (t := target) state
    · have ran : execBasic state state.pc (.addImm dst s 0) = some (state.setReg dst value) := by
        simp [execBasic, held]
        rfl
      simpa [moveTo, same] using Runs.setReg (u := ⟨.addImm dst s 0, dst, value⟩) ⟨rfl, ran, notSp⟩
  · exact Runs.ldrSlot body notSp held
  · cases held
    exact Runs.movImm notSp state imm

/-- A move puts its source's word in its destination, writing nothing except the destination
and `x17` for a destination in memory. -/
public theorem moveTo_runs : target.MoveToRuns := by
  intro base size state dst src value body ok _ held
  cases dst with
  | reg
    d =>
    have notSp : d ≠ .sp := by
      rintro rfl
      rcases ok with ok | ok <;> simp [kit, moves, regConv, scratch0] at ok
    have run := Runs.moveToReg body notSp held
    exact ⟨_, run.1, by simp [SelTarget.spotValue], [d], run.2, by simp [SelTarget.spotRegs]⟩
  | slot
    offset =>
    suffices
      ∃ next,
        Runs (moveTo (.slot offset) src) [.x17] [base.toNat + offset] state next ∧
          target.spotValue next (.slot offset) = some value
      from this.elim fun next h => ⟨next, h.1.1, h.2, [.x17], h.1.2, by simp [kit, moves, scratch1]⟩
    have via {pre : List Instr} {r : Reg} {mid : MachState} (first : Runs pre [.x17] [] state mid)
      (held' : mid.regs r = some value) :
      ∃ next,
        Runs (pre ++ [.str .w8 r .sp offset]) [.x17] [base.toNat + offset] state next ∧
          target.spotValue next (.slot offset) = some value :=
      let st := Runs.strSlot (body.of_writes ⟨_, _, first.2, first.1.sp⟩) held' ok
      ⟨_, (first.append st.1).mono (by simp) (by simp), st.2⟩
    rcases src with (r | from_) | imm
    · simpa [moveTo] using via (.nil (t := target) state) held
    · by_cases same : offset = from_
      · subst same
        exact ⟨state, by simpa [moveTo] using SelTarget.Runs.nil (t := target) state, held⟩
      · simpa [moveTo, same, scratch1] using
          via (Runs.ldrSlot body (show scratch1 ≠ .sp by decide) held) (by simp)
    · cases held
      exact via (r := .x17) (Runs.movImm (by decide) state imm) (by simp [scratch1])

/-- Every instruction of a move is plain. -/
public theorem moveTo_plain (dst : Spot) (src : Src) :
    ∀ instr ∈ moveTo dst src, ∀ l, instr ≠ .label l := fun instr mem l e => by
  subst e
  rcases dst with d | o <;> rcases src with (s | o') | imm <;> simp only [moveTo] at mem <;>
    (try split at mem) <;>
    simp at mem

/-- A move defines no label. -/
public theorem moveTo_noLabels : ∀ dst src, target.NoLabels (target.kit.moveTo dst src) :=
  fun dst src instr mem l h => moveTo_plain dst src instr mem l ((target_ctl_label instr l).mp h)

/-- Shared load-store RISC selection interface instantiated for AArch64. -/
public abbrev riscSel : RiscSel target where
  toReg := A64.toReg
  toRegExtra := []
  clobbers := [.x16, .x17, .x30]
  moveTo_runs := moveTo_runs
  wordBytes_le := by decide
  temp_ne_move := by decide
  temp_clobber := by decide
  move_clobber := by decide
  extra_ok _ h := by cases h
  clobber_ok r hr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  scratch_clobber r hr := by
    have h : r ∈ [Reg.x16, .x17] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  sp_not_clobber := by decide
  alloc_ok r hr := by
    have hall :=
      List.all_eq_true.mp
        (by decide :
          regConv.allocatable.all
              (fun r =>
                r != .sp && ![Reg.x16, .x17, .x30].contains r && !regConv.scratch.contains r) =
            true)
        r hr
    simpa [target, kit, moves, regConv, and_assoc] using hall
  undef_false _ _ := rfl
  toReg_reg_loc _ _ := rfl
  toReg_reg_other scratch src hnot := by
    rcases src with (r | o) | imm
    · exact absurd rfl (hnot r)
    · exact .inl rfl
    · exact .inl rfl
  toReg_runs {base size state scratch src value} body hscr held := by
    have notSp : scratch ≠ .sp := by rcases hscr with rfl | rfl <;> decide
    rcases src with (r | off) | imm
    · exact ⟨state, .nil (t := target) state, held⟩
    · exact ⟨_, Runs.moveToReg body notSp held, by simp [A64.toReg]⟩
    · exact ⟨_, Runs.moveToReg body notSp held, by simp [A64.toReg]⟩

/-- `riscSel.resultReg` agrees with `A64.resultReg`. -/
@[simp]
public theorem riscSel_resultReg (dst : Spot) : riscSel.resultReg dst = resultReg dst := by
  cases dst <;> rfl

/-- `riscSel.finish` agrees with `A64.finish`. -/
@[simp]
public theorem riscSel_finish (dst : Spot) : riscSel.finish dst = finish dst := by
  simp [RiscSel.finish, finish]

end Millipede.A64
