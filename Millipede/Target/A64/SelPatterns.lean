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

/-- Parameters for a single plain instruction that writes a memory word. This is data. -/
public structure StoreSpec where
  /-- the store instruction being executed -/
  instr : Instr
  /-- the destination byte address -/
  addr : Nat
  /-- the store width in bytes -/
  count : Nat
  /-- the word value being stored -/
  value : BitVec 64
  /-- the resulting memory after the store -/
  mem : Memory

/-- Evidence that `spec.instr` stores `spec.value` of width `spec.count ≤ 8` at `spec.addr` in
`state`, updating only memory to `spec.mem`. This is proof-only evidence. -/
public structure StoreStep (spec : StoreSpec) (state : MachState) : Prop where
  /-- the store instruction is plain -/
  plain : target.ctl spec.instr = .plain
  /-- the store width fits within one 8-byte word -/
  widthLe : spec.count ≤ 8
  /-- storing `spec.value` into `state.mem` produces `spec.mem` -/
  stored : storeWord state.mem spec.count spec.addr spec.value = some spec.mem
  /-- executing `spec.instr` updates only memory to `spec.mem` -/
  ran : execBasic state state.pc spec.instr = some { state with mem := spec.mem }

/-- Setting a register writes it. -/
public theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes [r] [] state (state.setReg r value) :=
  ⟨⟨fun _ h => by simp_all, fun _ h => by
      simp only [MachState.setReg_regs]
      split <;> simp_all, rfl, rfl⟩,
    fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- An instruction that sets a register other than `sp` runs straight and writes it. -/
public theorem Runs.setReg {u : RegUpdate} {state : MachState} (step : SetRegStep u state) :
    Runs [u.instr] [u.reg] [] state (state.setReg u.reg u.value) := by
  have notSp : u.reg ≠ .sp := step.notSp
  have spKept :
    target.regs (state.setReg u.reg u.value) target.sp = target.regs state target.sp := by
    simp [target, MachState.setReg, Ne.symm notSp]
  exact
    ⟨SelTarget.Straight.cons (t := target) u.instr [] state (state.setReg u.reg u.value)
        (state.setReg u.reg u.value) step.plain step.ran spKept (.nil _),
      writes_setReg state u.reg u.value⟩

/-- A straight run followed by a register-setting instruction extends the run with that register. -/
public theorem Runs.then_setReg {pre : List Instr} {regs : List Reg} {state mid : MachState}
    {u : RegUpdate} (run : Runs pre regs [] state mid) (step : SetRegStep u mid) :
    Runs (pre ++ [u.instr]) (regs ++ [u.reg]) [] state (mid.setReg u.reg u.value) :=
  run.append (Runs.setReg step)

/-- A store instruction writes only the word at `spec.addr`. -/
public theorem Runs.store {spec : StoreSpec} {state : MachState} (step : StoreStep spec state) :
    Runs [spec.instr] [] [spec.addr] state { state with mem := spec.mem } := by
  have stored : storeWord state.mem spec.count spec.addr spec.value = some spec.mem := step.stored
  have widthLe : spec.count ≤ 8 := step.widthLe
  obtain ⟨_, hmem⟩ := SelTarget.storeWord_some.mp stored
  refine
    ⟨SelTarget.Straight.cons (t := target) spec.instr [] state { state with mem := spec.mem }
        { state with mem := spec.mem } step.plain step.ran rfl (.nil _),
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
  have firstRan :
    execBasic state state.pc (.movz dst (chunk (wordOf value) 0) 0) =
      some (state.setReg dst (BitVec.ofNat 64 (chunk (wordOf value) 0))) := by
    simp [execBasic]
    rfl
  have first :=
    Runs.setReg (u :=
      ⟨.movz dst (chunk (wordOf value) 0) 0, dst, BitVec.ofNat 64 (chunk (wordOf value) 0)⟩)
      (state := state) ⟨rfl, firstRan, notSp⟩
  have run := first.append (Runs.movks dst (wordOf value) notSp 3 1 _ (by simp [chunk]))
  rw [A64.movImm, show [1, 2, 3] = List.range' 1 3 from rfl]
  simpa [wordOf,
    show BitVec.ofNat 64 (value % 2 ^ 64) = .ofNat 64 value from
        BitVec.eq_of_toNat_eq (by simp)] using
    run.mono (regs' := [dst]) (words' := []) (by simp) (by simp)

/-! ## Words of the frame -/

/-- Frame body stack base, frame byte size, and machine state for a selection-pattern step. This
is data. -/
public structure BodyCtx where
  /-- the stack pointer value in the body of the frame -/
  base : BitVec 64
  /-- the frame size in bytes -/
  size : Nat
  /-- the machine state before the step -/
  state : MachState

/-- Parameters for loading a frame word into a register. This is data. -/
public structure SlotLoad where
  /-- the destination register -/
  dst : Reg
  /-- the byte offset of the frame slot from `sp` -/
  offset : Nat
  /-- the word held in the frame slot -/
  value : BitVec 64

/-- Parameters for storing a register into a frame word. This is data. -/
public structure SlotStore where
  /-- the source register holding the word to store -/
  src : Reg
  /-- the byte offset of the frame slot from `sp` -/
  offset : Nat
  /-- the word being stored -/
  value : BitVec 64

/-- Parameters for moving a source operand into a register. This is data. -/
public structure RegMove where
  /-- the destination register -/
  dst : Reg
  /-- the source operand -/
  src : Src
  /-- the word held by `src` -/
  value : BitVec 64

/-- A frame word reads as the eight bytes at `sp` plus its offset. -/
public theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) =
      (state.regs .sp).bind fun sp =>
        loadWord 64 state.mem 8 (sp + BitVec.ofNat 64 offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef]

/-- A load of a frame word through `sp` sets the register to the word. -/
public theorem Runs.ldrSlot {b : BodyCtx} (body : InBody target b.base b.size b.state)
    {load : SlotLoad} (notSp : load.dst ≠ .sp)
    (held : target.spotValue b.state (.slot load.offset) = some load.value) :
    Runs [.ldr .w8 load.dst .sp load.offset] [load.dst] [] b.state
      (b.state.setReg load.dst load.value) := by
  have sp : b.state.regs .sp = some b.base := body.sp
  rw [spotValue_slot, sp] at held
  simp at held
  have ran :
    execBasic b.state b.state.pc (.ldr .w8 load.dst .sp load.offset) =
      some (b.state.setReg load.dst load.value) := by
    simp [execBasic, MachState.load, MachState.addr, sp, body.aligned, Flat.Width.bytes, held]
    rfl
  exact
    Runs.setReg (u := ⟨.ldr .w8 load.dst .sp load.offset, load.dst, load.value⟩) ⟨rfl, ran, notSp⟩

/-- The state after a store of a word to memory at an address. -/
@[expose]
public def MachState.stored (state : MachState) (addr : Nat) (value : BitVec 64) : MachState :=
  { state with mem := state.mem.writeNat addr 8 value.toNat }

/-- A store of a register to a frame word through `sp` writes it, which then reads as the value. -/
public theorem Runs.strSlot {b : BodyCtx} (body : InBody target b.base b.size b.state)
    {st : SlotStore} (held : b.state.regs st.src = some st.value) (fits : st.offset + 8 ≤ b.size) :
    Runs [.str .w8 st.src .sp st.offset] [] [b.base.toNat + st.offset] b.state
        (b.state.stored (b.base.toNat + st.offset) st.value) ∧
      target.spotValue (b.state.stored (b.base.toNat + st.offset) st.value) (.slot st.offset) =
        some st.value := by
  have sp : b.state.regs .sp = some b.base := body.sp
  have noWrap := body.noWrap
  have noWrap64 : b.base.toNat + b.size < 2 ^ 64 := by simpa using noWrap
  have writable : b.state.mem.writable (b.base.toNat + st.offset) 8 = true :=
    SelTarget.writable_sub body.writable (by omega) (by omega)
  have stored := (SelTarget.storeWord_some (value := st.value)).mpr ⟨writable, rfl⟩
  have ran :
    execBasic b.state b.state.pc (.str .w8 st.src .sp st.offset) =
      some
        { b.state with
          mem := b.state.mem.writeNat (b.base.toNat + st.offset) 8 st.value.toNat } := by
    simp [execBasic, MachState.store, MachState.addr, sp, body.aligned, Flat.Width.bytes, held,
      Nat.mod_eq_of_lt (show b.base.toNat + st.offset < 2 ^ 64 by omega), stored]
  refine
    ⟨Runs.store (spec :=
        ⟨.str .w8 st.src .sp st.offset, b.base.toNat + st.offset, 8, st.value,
          b.state.mem.writeNat (b.base.toNat + st.offset) 8 st.value.toNat⟩)
        ⟨rfl, Nat.le_refl 8, stored, ran⟩,
      ?_⟩
  rw [SelTarget.spotValue_slot_at ⟨sp, fun _ => rfl, by omega⟩]
  exact loadWord_writeNat writable st.value

/-- A move to a register other than `sp` sets it to the source's word. -/
public theorem Runs.moveToReg {b : BodyCtx} (body : InBody target b.base b.size b.state)
    {mv : RegMove} (notSp : mv.dst ≠ .sp) (held : target.srcValue b.state mv.src = some mv.value) :
    Runs (moveTo (.reg mv.dst) mv.src) [mv.dst] [] b.state (b.state.setReg mv.dst mv.value) := by
  cases mv with
  | mk dst src value =>
    rcases src with (s | off) | imm
    · simp only [SelTarget.srcValue, SelTarget.spotValue] at held
      by_cases same : dst = s
      · subst same
        simp only [moveTo, ite_true, MachState.setReg_self held]
        exact .nil (t := target) b.state
      · have ran :
          execBasic b.state b.state.pc (.addImm dst s 0) = some (b.state.setReg dst value) := by
          simp [execBasic, held]
          rfl
        simpa [moveTo, same] using
          Runs.setReg (u := ⟨.addImm dst s 0, dst, value⟩) ⟨rfl, ran, notSp⟩
    · exact Runs.ldrSlot (b := b) body (load := ⟨dst, off, value⟩) notSp held
    · cases held
      exact Runs.movImm notSp b.state imm

/-- Proof-only outcome of running `moveTo dst src`, storing `value` in `dst` and writing only
`regs` and the words of `dst`. -/
public structure MoveToOut (base : BitVec 64) (state : MachState) (dst : Spot) (src : Src)
    (value : BitVec 64) (next : MachState) (regs : List Reg) : Prop where
  /-- the move runs straight from `state` to `next` -/
  run : target.Straight (target.kit.moveTo dst src) state next
  /-- `dst` holds `value` in `next` -/
  stored : target.spotValue next dst = some value
  /-- only `regs` and the words of `dst` are written -/
  writes : target.Writes regs (target.spotWords base dst) state next
  /-- every written register is allowed for `dst` -/
  regsOk :
    ∀ r ∈ regs,
      r ∈ target.spotRegs dst ∨
        (r = target.kit.moveScratch ∧ ∃ offset, dst = .slot offset) ∨
        (r ∈ target.kit.conv.scratch ∧ r ≠ target.kit.temp ∧ r ≠ target.kit.moveScratch)

/-- Bundled move inputs for `moveTo_out`. This is a mix of data and proof-only evidence. -/
public structure MoveToSite where
  /-- frame base and starting state -/
  body : BodyCtx
  /-- destination spot -/
  dst : Spot
  /-- source operand -/
  src : Src
  /-- word held by `src` in `body.state` -/
  value : BitVec 64
  /-- `body.state` lies in the frame body -/
  inBody : InBody target body.base body.size body.state
  /-- `dst` is a valid move destination -/
  dstOk : target.DstOk body.size dst
  /-- `src` holds `value` in `body.state` -/
  held : target.srcValue body.state src = some value

/-- A move puts its source's word in its destination with a structured `MoveToOut` outcome. -/
public theorem moveTo_out (s : MoveToSite) :
    ∃ next regs, MoveToOut s.body.base s.body.state s.dst s.src s.value next regs := by
  cases hdst : s.dst with
  | reg
    d =>
    have notSp : d ≠ .sp := by
      rintro rfl
      have hok := s.dstOk
      rw [hdst] at hok
      rcases hok with hok | hok <;> simp [kit, moves, regConv, scratch0] at hok
    have run := Runs.moveToReg (b := s.body) s.inBody (mv := ⟨d, s.src, s.value⟩) notSp s.held
    exact ⟨_, [d], run.1, by simp [SelTarget.spotValue], run.2, by simp [SelTarget.spotRegs]⟩
  | slot
    offset =>
    have hok : target.DstOk s.body.size (.slot offset) := by
      rw [← hdst]
      exact s.dstOk
    suffices
      ∃ next,
        Runs (moveTo (.slot offset) s.src) [.x17] [s.body.base.toNat + offset] s.body.state next ∧
          target.spotValue next (.slot offset) = some s.value
      from this.elim fun next h => ⟨next, [.x17], h.1.1, h.2, h.1.2, by simp [kit, moves, scratch1]⟩
    have via {pre : List Instr} {r : Reg} {mid : MachState}
      (first : Runs pre [.x17] [] s.body.state mid) (held' : mid.regs r = some s.value) :
      ∃ next,
        Runs (pre ++ [.str .w8 r .sp offset]) [.x17] [s.body.base.toNat + offset] s.body.state
            next ∧
          target.spotValue next (.slot offset) = some s.value :=
      let st :=
        Runs.strSlot (b := ⟨s.body.base, s.body.size, mid⟩)
          (s.inBody.of_writes ⟨_, _, first.2, first.1.sp⟩) (st := ⟨r, offset, s.value⟩) held' hok
      ⟨_, (first.append st.1).mono (by simp) (by simp), st.2⟩
    rcases hsrc : s.src with (r | from_) | imm
    · simpa [moveTo] using
        via (.nil (t := target) s.body.state)
          (by simpa [hsrc, SelTarget.srcValue, SelTarget.spotValue] using s.held)
    · by_cases same : offset = from_
      · subst same
        refine ⟨s.body.state, ?_, by simpa [hsrc, SelTarget.srcValue] using s.held⟩
        simp only [moveTo, ite_true]
        exact .nil (t := target) s.body.state
      · simpa [moveTo, same, scratch1] using
          via
            (Runs.ldrSlot (b := s.body) s.inBody (load := ⟨scratch1, from_, s.value⟩)
              (show scratch1 ≠ .sp by decide) (by simpa [hsrc, SelTarget.srcValue] using s.held))
            (by simp [scratch1])
    · have hval : BitVec.ofNat 64 imm = s.value :=
        Option.some.inj (by simpa [hsrc, SelTarget.srcValue] using s.held)
      exact via (r := .x17) (Runs.movImm (by decide) s.body.state imm) (by simp [scratch1, hval])

/-- A move puts its source's word in its destination, writing nothing except the destination
and `x17` for a destination in memory. -/
public theorem moveTo_runs : target.MoveToRuns := by
  intro base size state dst src value body ok _ held
  obtain ⟨next, regs, mout⟩ := moveTo_out ⟨⟨base, size, state⟩, dst, src, value, body, ok, held⟩
  exact ⟨next, mout.run, mout.stored, regs, mout.writes, mout.regsOk⟩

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

end Millipede.A64
