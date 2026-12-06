module

public import Millipede.Target.X64.SelMem
public import Millipede.Target.X64.SelLemmas

/-!
# The patterns that neither call nor return

`selectStep` proves that the pattern of a Lin instruction that neither calls
nor returns runs in `stepCode` from a state that agrees with Lin to the start of the pattern Lin
goes to next, in a state that agrees with Lin's state after its step.

Most patterns load their operands into registers, apply one operation and store the result to
the destination's spot. The run lemmas `run_moveTo_reg`, `run_toReg`, `run_toAluSrc`,
`run_storeLoc` and `run_result` run those pieces and say what they write, as `Writes`.
`agrees_step` turns what a pattern writes into agreement after Lin's step. The registers it may
write are the destination, the scratch registers, registers dead after the instruction and
registers it gives back, which `PatternWrites` records. The words it may write are the
destination's spill slot and the save slots.

`step_def` serves the patterns that run straight through and write one destination, and it is
used by `step_mov`, `step_frameAddr` and `step_load`. Binary operations compute their result
with `bin_alu`, `bin_mul`, `bin_setcc`, `bin_shiftI` and `bin_shiftCL`, and `step_binRan` then
gives agreement. `step_div` covers division, whose pattern keeps `rax` and `rdx` in save slots
with `run_saves` and `run_restores` and jumps over the division when the divisor is zero.
`step_store` stores what Lin stores through `Agrees.of_linStore`. `step_label`, `step_tick`,
`step_jmp`, `step_jnz` and `step_jcmp` follow Lin's control flow, and `step_cond` serves the
conditional jumps.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-! ## The frame inside a pattern -/

/-- What every state inside a pattern keeps of the frame: `rsp` is the body's, the frame may be
written and does not wrap, and every byte is defined. This is proof-only evidence. -/
structure InFrame (ctx : SelCtx) (frameAt : FrameAt) (state : MachState) : Prop where
  /-- `rsp` is the body's -/
  rsp : state.regs .rsp = some frameAt.rsp
  /-- the frame may be written -/
  writable : state.mem.writable frameAt.rsp.toNat ctx.frame.stackBytes = true
  /-- the frame does not wrap -/
  noWrap : frameAt.rsp.toNat + ctx.frame.stackBytes < 2 ^ 64
  /-- every byte is defined -/
  defined : ∀ a, state.undef a = false

theorem Agrees.inFrame {ctx : SelCtx} {frameAt : FrameAt} {lin : Lin.State (Loc Reg) 64}
    {mach : MachState} (agrees : Agrees ctx frameAt lin mach) : InFrame ctx frameAt mach :=
  have := agrees.frameTop
  ⟨agrees.rsp, Memory.writable_sub agrees.stackWritable.2 agrees.stackWritable.1 (by omega),
    by have := agrees.noWrap; omega, agrees.defined⟩

theorem InFrame.writes {ctx : SelCtx} {frameAt : FrameAt} {state next : MachState}
    {regs : List Reg} {words : List Nat} (inFrame : InFrame ctx frameAt state)
    (writes : Writes regs words state next) (noRsp : Reg.rsp ∉ regs) : InFrame ctx frameAt next :=
  ⟨(writes.regs _ noRsp).trans inFrame.rsp,
    by simpa [Memory.writable, writes.regions] using inFrame.writable, inFrame.noWrap,
    writes.defined inFrame.defined⟩

/-- A word of the frame addressed from `rsp` is at `rsp` plus its offset and may be written. -/
theorem InFrame.word {ctx : SelCtx} {frameAt : FrameAt} {state : MachState}
    (inFrame : InFrame ctx frameAt state) {offset : Nat} (fits : offset + 8 ≤ ctx.frame.stackBytes) :
    state.addr { base := .rsp, disp := (offset : Int) } = some (frameAt.rsp.toNat + offset) ∧
      state.mem.writable (frameAt.rsp.toNat + offset) 8 = true :=
  ⟨MachState.addr_rsp inFrame.rsp offset (by have := inFrame.noWrap; omega),
    Memory.writable_sub inFrame.writable (by omega) (by omega)⟩

/-- A spill slot lies below the data block, so in the frame. -/
theorem spill_fits (fn : Lin.Fn (Loc Reg)) {n : Nat} (h : n < fn.stackSlots) :
    (SelCtx.ofFn fn).frame.spillOffset n + 8 ≤ (SelCtx.ofFn fn).frame.dataOffset ∧
      (SelCtx.ofFn fn).frame.dataOffset ≤ (SelCtx.ofFn fn).frame.stackBytes :=
  ⟨Frame.spill_below_data _ n h,
    Nat.le_trans (Frame.dataOffset_le_stackBytes _).1 (Frame.dataOffset_le_stackBytes _).2⟩

/-- The words of the frame a location's spot names: its spill slot's, if it is one. -/
def SelCtx.locWords (ctx : SelCtx) (rsp : BitVec 64) : Loc Reg → List Nat
  | .reg _ => []
  | .stack n => [rsp.toNat + ctx.frame.spillOffset n]

/-! ## Running the pieces of a pattern -/

/-- The word a source holds, read in the machine: `srcValue` of a register or a word, and an
immediate modulo `2^64`. -/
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

/-- Bringing a source into a register leaves its word in the register `toReg` names and writes
nothing but the scratch register. -/
theorem run_toReg (scratch : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : state.srcValue src = some value) :
    ∃ next, execStraight (toReg scratch src).code state = some next ∧
      next.regs (toReg scratch src).reg = some value ∧ Writes [scratch] [] state next ∧
      next.flags = state.flags := by
  rcases src with (r | m) | imm
  · exact ⟨state, rfl, held, (Writes.refl _).mono (by simp) (by simp), rfl⟩
  all_goals exact run_moveTo_reg scratch scratch _ held

/-- The word an ALU operand holds. -/
def AluSrc.value (state : MachState) : AluSrc → Option (BitVec 64)
  | .reg r => state.regs r
  | .imm value => some (BitVec.ofInt 64 value)

/-- Preparing an ALU operand leaves its word in the operand and writes nothing but the scratch
register. -/
theorem run_toAluSrc (scratch : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : state.srcValue src = some value) :
    ∃ next, execStraight (toAluSrc scratch src).code state = some next ∧
      (toAluSrc scratch src).operand.value next = some value ∧ Writes [scratch] [] state next ∧
      next.flags = state.flags := by
  rcases src with (r | m) | imm
  · exact ⟨state, rfl, by simpa [toAluSrc, toReg, AluSrc.value, MachState.srcValue,
      MachState.spotValue] using held,
      (Writes.refl _).mono (by simp) (by simp), rfl⟩
  · simpa [toAluSrc, AluSrc.value] using run_toReg scratch _ held
  · simp only [srcValue_imm, Option.some.injEq] at held; subst held
    cases h : imm32Of imm with
    | some i =>
      exact ⟨state, by simp [toAluSrc, h, execStraight], by
        simp [toAluSrc, h, AluSrc.value, imm32Of_ofInt imm i h],
        (Writes.refl _).mono (by simp) (by simp), rfl⟩
    | none =>
      exact ⟨{ state.setReg scratch (BitVec.ofNat 64 (wordOf imm)) with rip := state.rip },
        by simp [toAluSrc, h, execStraight, execPlain], by
        simp [toAluSrc, h, AluSrc.value, MachState.setReg, ofNat_wordOf],
        Writes.setRegRip state scratch _ state.rip, rfl⟩

/-- `op dst, operand` computes the operation on the destination's word and the operand's. -/
theorem exec_aluInstr (op : AluOp) (dst : Reg) (operand : AluSrc) {state : MachState}
    {lhs rhs : BitVec 64} (rip : BitVec 64) (hl : state.regs dst = some lhs)
    (hr : operand.value state = some rhs) :
    execPlain state rip (aluInstr op dst operand) =
      some { (match (op.eval lhs rhs).value with
              | some value => state.setReg dst value
              | none => state) with flags := (op.eval lhs rhs).flags, rip } := by
  cases operand with
  | reg r =>
    simp only [AluSrc.value] at hr
    simp only [aluInstr, execPlain, hl, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  | imm i =>
    simp only [AluSrc.value, Option.some.injEq] at hr; subst hr
    simp only [aluInstr, execPlain, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl

/-- Storing a register to the spot of a location that selection accepts leaves the register's
word in the spot and writes nothing but the spot. -/
theorem run_storeLoc {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {state : MachState}
    (inFrame : InFrame (SelCtx.ofFn fn) frameAt state) {loc : Loc Reg} (ok : locOk fn loc = true)
    (scratch s : Reg) {value : BitVec 64} (held : state.regs s = some value) :
    ∃ next, execStraight (moveTo scratch ((SelCtx.ofFn fn).spot loc) (.loc (.reg s))) state =
        some next ∧
      next.spotValue ((SelCtx.ofFn fn).spot loc) = some value ∧
      Writes (locRegs loc) ((SelCtx.ofFn fn).locWords frameAt.rsp loc) state next ∧
      next.flags = state.flags := by
  cases loc with
  | reg d =>
    obtain ⟨next, ran, value', writes, flags⟩ :=
      run_moveTo_reg scratch d (.loc (.reg s)) (state := state) held
    exact ⟨next, ran, value', writes.mono (by simp [locRegs]) (by simp), flags⟩
  | stack n =>
    simp only [locOk, decide_eq_true_eq] at ok
    have fits := spill_fits fn ok
    obtain ⟨addr, writable⟩ := inFrame.word (offset := (SelCtx.ofFn fn).frame.spillOffset n)
      (by omega)
    refine ⟨{ state.stored 8 (frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n) value with
      rip := state.rip }, ?_, ?_,
      ((Writes.stored state _ value).trans (Writes.rip _ state.rip)).mono (by simp)
        (by simp [SelCtx.locWords]), rfl⟩
    · simp [SelCtx.spot, Frame.spillMem, moveTo, execStraight, execPlain, held, MachState.store,
        addr, MachState.storeAt_some value writable]
    · have held' : (state.stored 8 (frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n)
          value).regs .rsp = some frameAt.rsp := inFrame.rsp
      simp only [SelCtx.spot, Frame.spillMem, MachState.spotValue_rip]
      have addr' := MachState.addr_rsp held' ((SelCtx.ofFn fn).frame.spillOffset n)
        (by have := inFrame.noWrap; omega)
      simp only [MachState.spotValue, MachState.load, addr', Option.bind_eq_bind, Option.bind_some,
        MachState.loadAt_stored_same8 state value writable]

/-- Moving a source to the spot of a location, as the pattern of `mov` does, leaves the source's
word in the spot and writes nothing but the spot and `r11`. -/
theorem run_moveLoc {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {state : MachState}
    (inFrame : InFrame (SelCtx.ofFn fn) frameAt state) {dst : Loc Reg} (ok : locOk fn dst = true)
    (src : Lin.Operand (Loc Reg)) {value : BitVec 64}
    (held : state.srcValue ((SelCtx.ofFn fn).src src) = some value) :
    ∃ next, execStraight (moveTo .r11 ((SelCtx.ofFn fn).spot dst) ((SelCtx.ofFn fn).src src)) state =
        some next ∧
      next.spotValue ((SelCtx.ofFn fn).spot dst) = some value ∧
      Writes (.r11 :: locRegs dst) ((SelCtx.ofFn fn).locWords frameAt.rsp dst) state next ∧
      next.flags = state.flags := by
  -- through `r11`: load the source there, then store it
  have through : ∀ src' : Src, state.srcValue src' = some value →
      moveTo .r11 ((SelCtx.ofFn fn).spot dst) src' =
        moveTo .r11 (.reg .r11) src' ++ moveTo .r11 ((SelCtx.ofFn fn).spot dst) (.loc (.reg .r11)) →
      ∃ next, execStraight (moveTo .r11 ((SelCtx.ofFn fn).spot dst) src') state = some next ∧
        next.spotValue ((SelCtx.ofFn fn).spot dst) = some value ∧
        Writes (.r11 :: locRegs dst) ((SelCtx.ofFn fn).locWords frameAt.rsp dst) state next ∧
        next.flags = state.flags := by
    intro src' held' split
    obtain ⟨loaded, runLoad, valueLoad, writesLoad, flagsLoad⟩ :=
      run_moveTo_reg .r11 .r11 src' held'
    obtain ⟨stored, runStore, valueStore, writesStore, flagsStore⟩ :=
      run_storeLoc (inFrame.writes writesLoad (by simp)) ok .r11 .r11 valueLoad
    exact ⟨stored, by rw [split, execStraight_append, runLoad, Option.bind_some, runStore],
      valueStore, writesLoad.trans writesStore, flagsStore.trans flagsLoad⟩
  cases dst with
  | reg d =>
    obtain ⟨next, ran, value', writes, flags⟩ := run_moveTo_reg .r11 d _ held
    exact ⟨next, ran, value', writes.mono (by simp [locRegs]) (by simp), flags⟩
  | stack n =>
    rcases src with (s | m) | imm
    · obtain ⟨next, ran, value', writes, flags⟩ :=
        run_storeLoc inFrame ok .r11 s (by simpa [SelCtx.src, SelCtx.spot, MachState.srcValue,
          MachState.spotValue] using held)
      exact ⟨next, ran, value', writes.mono (by simp [locRegs]) (by simp), flags⟩
    · by_cases same : n = m
      · subst same
        exact ⟨state, by simp [SelCtx.src, SelCtx.spot, moveTo, execStraight], held,
          (Writes.refl _).mono (by simp) (by simp), rfl⟩
      · exact through _ held (by
          have : (SelCtx.ofFn fn).frame.spillMem n ≠ (SelCtx.ofFn fn).frame.spillMem m := by
            simp [Frame.spillMem, Frame.spillOffset]; omega
          simp [SelCtx.src, SelCtx.spot, moveTo, this])
    · exact through _ held (by simp [SelCtx.src, SelCtx.spot, moveTo])

/-- A location the code writes neither as a register nor in a word keeps its spot's word. -/
theorem spotValue_kept {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {state next : MachState}
    {regs : List Reg} {words : List Nat} (inFrame : InFrame (SelCtx.ofFn fn) frameAt state)
    (writes : Writes regs words state next) (noRsp : Reg.rsp ∉ regs) {loc : Loc Reg}
    (ok : locOk fn loc = true) (notReg : ∀ r, loc = .reg r → r ∉ regs)
    (apart : ∀ n, loc = .stack n → ∀ w ∈ words,
      frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n + 8 ≤ w ∨
        w + 8 ≤ frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n) :
    next.spotValue ((SelCtx.ofFn fn).spot loc) = state.spotValue ((SelCtx.ofFn fn).spot loc) := by
  cases loc with
  | reg r => exact writes.regs r (notReg r rfl)
  | stack n =>
    simp only [locOk, decide_eq_true_eq] at ok
    have := spill_fits fn ok
    exact writes.load_apart noRsp inFrame.defined inFrame.rsp
      (by have := inFrame.noWrap; omega) (apart n rfl)

/-! ## Agreement after a pattern -/

/-- The registers and words that the pattern of an instruction writes, as the step lemma needs
them: no register is `rsp`, each register is the instruction's destination, a scratch or
reserved register, a register dead after the instruction or one the pattern gives back, a
callee-saved one is the destination, and each word is private to the frame and apart from every
spill slot but the destination's. This is proof-only evidence. -/
structure PatternWrites (fn : Lin.Fn (Loc Reg)) (frameAt : FrameAt) (pc : Nat)
    (instr : Lin.Instr (Loc Reg)) (regs : List Reg) (words : List Nat) (mach mach' : MachState) :
    Prop where
  /-- `rsp` is not written -/
  noRsp : Reg.rsp ∉ regs
  /-- each register written is the destination, reserved, dead after, or given back -/
  regOk : ∀ r ∈ regs, Loc.reg r ∈ Backend.defsOf instr ∨ r ∈ reservedRegs ∨
    (SelCtx.ofFn fn).live.regLiveAfter pc r = false ∨ mach'.regs r = mach.regs r
  /-- a callee-saved register written is the destination -/
  callee : ∀ r ∈ regs, r ∈ calleeSaved → Loc.reg r ∈ Backend.defsOf instr
  /-- each word written is private to the frame and apart from other spill slots -/
  wordOk : ∀ w ∈ words, frameAt.Private (SelCtx.ofFn fn).frame w ∧
    ∀ n, n < fn.stackSlots → Loc.stack n ∉ Backend.defsOf instr →
      frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n + 8 ≤ w ∨
        w + 8 ≤ frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n

/-- The registers an instruction writes are among those the function writes. -/
theorem defsOf_written (instr : Lin.Instr (Loc Reg)) {r : Reg}
    (h : Loc.reg r ∈ Backend.defsOf instr) : r ∈ instrWrittenRegs instr := by
  cases instr with
  | call _ _ dsts =>
    simp only [Backend.defsOf] at h; exact List.mem_flatMap.mpr ⟨_, h, by simp [locRegs]⟩
  | mov dst _ | bin dst _ _ _ | frameAddr dst _ | load dst _ _ _ | syscall _ dst =>
    simp only [Backend.defsOf, List.mem_singleton] at h; subst h; simp [instrWrittenRegs, locRegs]
  | _ => simp [Backend.defsOf] at h

/-- A callee-saved register an instruction writes is saved by the prologue. -/
theorem defsOf_saved {fn : Lin.Fn (Loc Reg)} {pc : Nat} {instr : Lin.Instr (Loc Reg)}
    (at_ : fn.code[pc]? = some instr) {r : Reg} (h : Loc.reg r ∈ Backend.defsOf instr)
    (callee : r ∈ calleeSaved) : r ∈ (SelCtx.ofFn fn).frame.savedRegs := by
  show r ∈ savedRegsOf calleeSaved fn
  simp only [savedRegsOf, List.mem_filter, List.contains_iff_mem, List.mem_append, List.mem_flatMap]
  exact ⟨callee, .inr ⟨instr, List.mem_of_getElem? at_, defsOf_written instr h⟩⟩

/-- **A pattern that writes as `PatternWrites` says keeps agreement across Lin's step.** When the
new Lin state has the same memory and events, its next instruction is a successor of the
instruction, the instruction's destinations hold their new words and every other location keeps
its word, the state after the pattern agrees with it. -/
theorem agrees_step {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin lin' : Lin.State (Loc Reg) 64} {mach mach' : MachState} {instr : Lin.Instr (Loc Reg)}
    {regs : List Reg} {words : List Nat} (sel : select fn = .ok instrs)
    (agrees : Agrees (SelCtx.ofFn fn) frameAt lin mach) (at_ : fn.code[lin.pc]? = some instr)
    (succ : lin'.pc ∈ Backend.successors (SelCtx.ofFn fn).live.code lin.pc (instrIndex instr))
    (mem : lin'.mem = lin.mem) (world : lin'.world = lin.world)
    (writes : Writes regs words mach mach')
    (pw : PatternWrites fn frameAt lin.pc instr regs words mach mach')
    (defs : ∀ loc ∈ Backend.defsOf instr,
      mach'.spotValue ((SelCtx.ofFn fn).spot loc) = some (lin'.vals loc))
    (vals : ∀ loc, loc ∉ Backend.defsOf instr → lin'.vals loc = lin.vals loc) :
    Agrees (SelCtx.ofFn fn) frameAt lin' mach' := by
  have ok := select_ok sel
  refine agrees.of_writes writes pw.noRsp
    (fun r hr callee => defsOf_saved at_ (pw.callee r hr callee) callee)
    (fun w hw => (pw.wordOk w hw).1) mem world (fun loc live => ?_)
  -- a live location is the destination, or was live before and is untouched
  rcases (liveAt ok at_).after lin'.pc succ loc live with isDef | before
  · exact defs loc isDef
  by_cases isDef : loc ∈ Backend.defsOf instr
  · exact defs loc isDef
  rw [vals loc isDef, ← agrees.live loc before]
  have locOk' := live_locOk ok before
  cases loc with
  | reg r =>
    by_cases written : r ∈ regs
    · rcases pw.regOk r written with h | h | h | h
      · exact absurd h isDef
      · simp [locOk, h] at locOk'
      · simp [regLiveAfter_of_succ at_ succ live] at h
      · exact h
    · exact writes.regs r written
  | stack n =>
    simp only [locOk, decide_eq_true_eq] at locOk'
    exact spotValue_kept agrees.inFrame writes pw.noRsp (by simpa [locOk] using locOk')
      (by simp) (fun n' e w hw => by cases e; exact (pw.wordOk w hw).2 n locOk' isDef)

/-! ## Patterns run straight -/

/-- Whether an instruction runs straight through and keeps `rsp`. -/
def Instr.plain (instr : Instr) : Bool := instr.isStraight && instr.keepsRsp

/-- A move runs straight through and keeps `rsp` when neither its destination nor its scratch
register is `rsp`. -/
theorem moveTo_plain {scratch : Reg} {dst : Spot} (src : Src) (hs : scratch ≠ .rsp)
    (hd : ∀ d, dst = .reg d → d ≠ .rsp) : ∀ i ∈ moveTo scratch dst src, i.plain = true := by
  intro i hi
  cases dst with
  | reg d =>
    have := hd d rfl
    rcases src with (s | m) | imm <;> simp only [moveTo] at hi <;> (try split at hi) <;>
      simp at hi <;> subst hi <;> simp [Instr.plain, Instr.isStraight, Instr.keepsRsp, this]
  | mem m =>
    rcases src with (s | m') | imm <;> simp only [moveTo] at hi <;> (try split at hi) <;>
      simp at hi <;> (try rcases hi with rfl | rfl) <;> (try subst hi) <;>
      simp [Instr.plain, Instr.isStraight, Instr.keepsRsp, hs]

theorem toReg_plain {scratch : Reg} (src : Src) (hs : scratch ≠ .rsp) :
    ∀ i ∈ (toReg scratch src).code, i.plain = true := by
  rcases src with (s | m) | imm <;> simp only [toReg] <;>
    first | simp | exact moveTo_plain _ hs (by simp; exact hs)

theorem toAluSrc_plain {scratch : Reg} (src : Src) (hs : scratch ≠ .rsp) :
    ∀ i ∈ (toAluSrc scratch src).code, i.plain = true := by
  rcases src with (s | m) | imm
  · simp [toAluSrc, toReg]
  · exact toReg_plain _ hs
  · simp only [toAluSrc]; split <;> simp [Instr.plain, Instr.isStraight, Instr.keepsRsp, hs]

/-- The spot of a location selection accepts is not `rsp`. -/
theorem spot_not_rsp {fn : Lin.Fn (Loc Reg)} {loc : Loc Reg} (ok : locOk fn loc = true) :
    ∀ d, (SelCtx.ofFn fn).spot loc = .reg d → d ≠ .rsp := by
  intro d h
  cases loc with
  | reg r =>
    simp only [SelCtx.spot, Spot.reg.injEq] at h; subst h
    intro e; subst e; simp [locOk, reservedRegs] at ok
  | stack n => simp [SelCtx.spot] at h

/-- A location selection accepts is not a scratch register. -/
theorem locOk_reg {fn : Lin.Fn (Loc Reg)} {r : Reg} (ok : locOk fn (.reg r) = true) :
    r ≠ .rsp ∧ r ≠ .rbp ∧ r ≠ .r10 ∧ r ≠ .r11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [locOk, reservedRegs] at ok

/-! ## Operands -/

/-- An operand whose locations are live holds Lin's word in the machine. -/
theorem Agrees.srcValue {ctx : SelCtx} {frameAt : FrameAt} {lin : Lin.State (Loc Reg) 64}
    {mach : MachState} (agrees : Agrees ctx frameAt lin mach) (op : Lin.Operand (Loc Reg))
    (live : ∀ loc, op = .loc loc → (ctx.live.liveBefore lin.pc).contains (locIndex loc) = true) :
    mach.srcValue (ctx.src op) = some (op.eval lin.vals) := by
  cases op with
  | loc loc => exact agrees.live loc (live loc rfl)
  | imm value => rfl

/-- An operand the code does not write keeps its word. -/
theorem srcValue_kept {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {state next : MachState}
    {regs : List Reg} {words : List Nat} (inFrame : InFrame (SelCtx.ofFn fn) frameAt state)
    (writes : Writes regs words state next) (noRsp : Reg.rsp ∉ regs) {op : Lin.Operand (Loc Reg)}
    (ok : ∀ loc, op = .loc loc → locOk fn loc = true)
    (notReg : ∀ r, op = .loc (.reg r) → r ∉ regs) (noWords : words = []) :
    next.srcValue ((SelCtx.ofFn fn).src op) = state.srcValue ((SelCtx.ofFn fn).src op) := by
  cases op with
  | imm _ => rfl
  | loc loc =>
    exact spotValue_kept inFrame writes noRsp (ok loc rfl) (fun r e => notReg r (by rw [e]))
      (fun n _ w hw => by simp [noWords] at hw)

/-- The facts every case of the step starts from: the function is selected, the machine agrees
with Lin, and the pattern of Lin's next instruction sits at its start. This is proof-only
evidence. -/
structure StepAt (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (frameAt : FrameAt)
    (lin : Lin.State (Loc Reg) 64) (mach : MachState) (instr : Lin.Instr (Loc Reg))
    (pat : List Instr) : Prop where
  /-- the function is selected -/
  sel : select fn = .ok instrs
  /-- the machine agrees with Lin -/
  agrees : Agrees (SelCtx.ofFn fn) frameAt lin mach
  /-- Lin's next instruction -/
  get : fn.code[lin.pc]? = some instr
  /-- its pattern -/
  selected : selectInstr (SelCtx.ofFn fn) lin.pc instr = .ok pat
  /-- the pattern sits at its start -/
  at_ : ∀ i (h : i < pat.length), instrs[patternStart fn lin.pc + i]? = some pat[i]
  /-- the next pattern starts after it -/
  next : patternStart fn (lin.pc + 1) = patternStart fn lin.pc + pat.length

/-- Every location an instruction reads is live before it. -/
theorem StepAt.reads {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {loc : Loc Reg}
    (mem : loc ∈ Backend.usesOf instr) :
    ((SelCtx.ofFn fn).live.liveBefore lin.pc).contains (locIndex loc) = true ∧
      locOk fn loc = true :=
  have live := (liveAt (select_ok h.sel) h.get).reads loc mem
  ⟨live, live_locOk (select_ok h.sel) live⟩

/-- An operand the instruction reads holds Lin's word in the machine. -/
theorem StepAt.srcValue {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) (op : Lin.Operand (Loc Reg))
    (mem : ∀ loc, op = .loc loc → loc ∈ Backend.usesOf instr) :
    mach.srcValue ((SelCtx.ofFn fn).src op) = some (op.eval lin.vals) :=
  h.agrees.srcValue op fun loc e => (h.reads (mem loc e)).1

/-- **A straight pattern that writes one destination simulates Lin's step.** When the pattern
runs straight through to a state that writes as `PatternWrites` says and holds `value` in the
destination's spot, Lin's step to the next instruction with `dst` set to `value` is simulated. -/
theorem step_def {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach mach' : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} {regs : List Reg} {words : List Nat}
    (h : StepAt fn instrs frameAt lin mach instr pat) {dst : Loc Reg} {value : BitVec 64}
    (defs : Backend.defsOf instr = [dst])
    (succ : Backend.successors (SelCtx.ofFn fn).live.code lin.pc (instrIndex instr) = [lin.pc + 1])
    (plain : ∀ i ∈ pat, i.plain = true) (ran : execStraight pat mach = some mach')
    (writes : Writes regs words mach mach')
    (pw : PatternWrites fn frameAt lin.pc instr regs words mach mach')
    (holds : mach'.spotValue ((SelCtx.ofFn fn).spot dst) = some value) :
    ∃ mach'', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach'' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst value } mach'' := by
  refine ⟨mach', ?_, ?_⟩
  · rw [h.next]
    exact codeSteps_keepsRsp instrs (fun i hi => by have := plain i hi; simp_all [Instr.plain])
      (fun i hi => by have := plain i hi; simp_all [Instr.plain]) h.at_
      ⟨frameAt.rsp, h.agrees.rsp, h.agrees.stackWritable.1, by
        have := h.agrees.frameTop; omega⟩ ran
  · refine agrees_step h.sel h.agrees h.get (by simp [succ]) rfl rfl writes pw ?_ ?_
    · intro loc hloc
      rw [defs, List.mem_singleton] at hloc; subst hloc
      simpa [Lin.setVal] using holds
    · intro loc hloc
      rw [defs, List.mem_singleton] at hloc
      simp [Lin.setVal, hloc]

/-- The locations an instruction writes are among those it names. -/
theorem defsOf_sub_instrLocs (instr : Lin.Instr (Loc Reg)) :
    ∀ loc ∈ Backend.defsOf instr, loc ∈ instrLocs instr := by
  cases instr <;> simp [Backend.defsOf, instrLocs] <;> intro loc h <;> exact .inr h

/-- A location the instruction writes is one selection accepts. -/
theorem StepAt.defOk {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {loc : Loc Reg}
    (mem : loc ∈ Backend.defsOf instr) : locOk fn loc = true :=
  (select_ok h.sel).locs _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨instr, List.mem_of_getElem? h.get, defsOf_sub_instrLocs instr loc mem⟩))

/-- A pattern that writes the scratch registers and its destination's spot writes as
`PatternWrites` says. -/
theorem StepAt.writesDst {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach mach' : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {dst : Loc Reg}
    (mem : dst ∈ Backend.defsOf instr) :
    PatternWrites fn frameAt lin.pc instr ([.r10, .r11] ++ locRegs dst)
      ((SelCtx.ofFn fn).locWords frameAt.rsp dst) mach mach' := by
  have ok := h.defOk mem
  have scratch : ∀ r ∈ [Reg.r10, .r11], r ∈ reservedRegs ∧ r ∉ calleeSaved := by
    simp [reservedRegs, calleeSaved]
  refine ⟨?_, fun r hr => ?_, fun r hr callee => ?_, fun w hw => ?_⟩
  · cases dst with
    | reg d => simp [locRegs, (locOk_reg ok).1.symm]
    | stack n => simp [locRegs]
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inr (.inl (scratch r hr).1)
    · cases dst with
      | reg d => simp only [locRegs, List.mem_singleton] at hr; subst hr; exact .inl mem
      | stack n => simp [locRegs] at hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact absurd callee (scratch r hr).2
    · cases dst with
      | reg d => simp only [locRegs, List.mem_singleton] at hr; subst hr; exact mem
      | stack n => simp [locRegs] at hr
  · cases dst with
    | reg d => simp [SelCtx.locWords] at hw
    | stack n =>
      simp only [SelCtx.locWords, List.mem_singleton] at hw; subst hw
      simp only [locOk, decide_eq_true_eq] at ok
      have := spill_fits fn ok
      refine ⟨⟨by omega, by omega⟩, fun n' _ notDef => ?_⟩
      have : n' ≠ n := fun e => notDef (e ▸ mem)
      simp only [Frame.spillOffset]
      rcases Nat.lt_or_gt_of_ne this with lt | lt
      · left; omega
      · right; omega

/-- The successors of an instruction that falls through are the next instruction. -/
theorem successors_next (code : List (Lin.Instr Nat)) (pc : Nat) (instr : Lin.Instr (Loc Reg))
    (falls : match instr with
      | .jmp _ | .jnz _ _ | .jcmp _ _ _ _ | .ret _ => False
      | _ => True) :
    Backend.successors code pc (instrIndex instr) = [pc + 1] := by
  cases instr <;> simp_all [Backend.successors, instrIndex]

/-- **The pattern of `mov` simulates Lin's step.** -/
theorem step_mov {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg}
    {src : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.mov dst src) pat) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst (src.eval lin.vals) } mach' := by
  have selected := h.selected
  simp only [selectInstr, Except.ok.injEq] at selected; subst selected
  have dstOk := h.defOk (loc := dst) (by simp [Backend.defsOf])
  obtain ⟨next, ran, holds, writes, -⟩ := run_moveLoc h.agrees.inFrame dstOk src
    (h.srcValue src fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs])
  have writes' : Writes ([.r10, .r11] ++ locRegs dst) ((SelCtx.ofFn fn).locWords frameAt.rsp dst)
      mach next := writes.mono (fun r hr => by
        simp only [List.mem_cons, List.mem_append] at hr ⊢; rcases hr with hr | hr <;> simp [hr])
      (fun w hw => hw)
  exact step_def h (dst := dst) (by simp [Backend.defsOf]) (successors_next _ _ _ trivial)
    (moveTo_plain _ (by decide) (spot_not_rsp dstOk)) ran writes'
    (h.writesDst (by simp [Backend.defsOf])) holds

/-- The register a pattern computes a location's word in is a scratch register or the
location's own, and not `rsp`. -/
theorem resultReg_spot {fn : Lin.Fn (Loc Reg)} {dst : Loc Reg} (ok : locOk fn dst = true) :
    resultReg ((SelCtx.ofFn fn).spot dst) ∈ [Reg.r10, .r11] ++ locRegs dst ∧
      resultReg ((SelCtx.ofFn fn).spot dst) ≠ .rsp := by
  cases dst with
  | reg d => simp [SelCtx.spot, resultReg, locRegs, (locOk_reg ok).1]
  | stack n => simp [SelCtx.spot, resultReg]

/-- Storing a computed word from a register to the destination's spot, after code that wrote
registers other than `rsp` and some words, writes those and the destination. -/
theorem run_result {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {mach mid : MachState}
    (inFrame : InFrame (SelCtx.ofFn fn) frameAt mach) {dst : Loc Reg} (ok : locOk fn dst = true)
    {regs : List Reg} {words : List Nat} (computed : Writes regs words mach mid)
    (noRsp : Reg.rsp ∉ regs) (s : Reg) {value : BitVec 64} (held : mid.regs s = some value) :
    ∃ next, execStraight (moveTo .r11 ((SelCtx.ofFn fn).spot dst) (.loc (.reg s))) mid = some next ∧
      next.spotValue ((SelCtx.ofFn fn).spot dst) = some value ∧
      Writes (regs ++ locRegs dst) (words ++ (SelCtx.ofFn fn).locWords frameAt.rsp dst) mach next := by
  obtain ⟨next, ran, holds, writes, -⟩ :=
    run_storeLoc (inFrame.writes computed noRsp) ok .r11 s held
  exact ⟨next, ran, holds, computed.trans writes⟩

/-- A displacement selection accepts is the offset, below `2^31`. -/
theorem SelCtx.disp_ok {ctx : SelCtx} {offset : Nat} {disp : Int} (h : ctx.disp offset = .ok disp) :
    disp = (offset : Int) ∧ offset < 2 ^ 31 := by
  simp only [SelCtx.disp, SelCtx.refuse] at h
  split at h
  · simp only [Except.ok.injEq] at h; exact ⟨h.symm, by assumption⟩
  · cases h

/-- **The pattern of `frameAddr` simulates Lin's step.** -/
theorem step_frameAddr {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {offset : Nat}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach (.frameAddr dst offset) pat) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1,
                   vals := Lin.setVal lin.vals dst
                     (BitVec.ofNat 64 (frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset + offset)) }
        mach' := by
  have selected := h.selected
  simp only [selectInstr, bind, Except.bind, pure, Except.pure] at selected
  split at selected
  · cases selected
  rename_i disp hdisp
  obtain ⟨rfl, small⟩ := SelCtx.disp_ok hdisp
  simp only [Except.ok.injEq] at selected; subst selected
  have dstOk := h.defOk (loc := dst) (by simp [Backend.defsOf])
  obtain ⟨inRes, resNotRsp⟩ := resultReg_spot dstOk
  -- `lea` computes the address of the data block's byte, wrapping as Lin does
  have lea : execStraight [.lea (resultReg ((SelCtx.ofFn fn).spot dst))
        { base := .rsp, disp := (((SelCtx.ofFn fn).frame.dataOffset + offset : Nat) : Int) }] mach =
      some { mach.setReg (resultReg ((SelCtx.ofFn fn).spot dst))
        (BitVec.ofNat 64 (frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset + offset))
          with rip := mach.rip } := by
    have address : BitVec.ofNat 64 ((frameAt.rsp + BitVec.ofInt 64
        (((SelCtx.ofFn fn).frame.dataOffset + offset : Nat) : Int)).toNat) =
        BitVec.ofNat 64 (frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset + offset) := by
      rw [disp_ofInt]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
      show _ = (frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.dataOffset + offset) % 2 ^ 64
      omega
    simp only [execStraight, execPlain, MachState.addr, h.agrees.rsp, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, address]
  obtain ⟨next, ran, holds, writes⟩ := run_result h.agrees.inFrame dstOk
    (value := BitVec.ofNat 64 (frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset + offset))
    (Writes.setRegRip mach (resultReg ((SelCtx.ofFn fn).spot dst))
      (BitVec.ofNat 64 (frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset + offset)) mach.rip)
    (by simp [resNotRsp.symm]) (resultReg ((SelCtx.ofFn fn).spot dst)) (by simp [MachState.setReg])
  replace writes := writes.mono (regs' := [.r10, .r11] ++ locRegs dst) (fun r hr => by
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | hr
    · exact inRes
    · exact List.mem_append_right _ hr) (words' := (SelCtx.ofFn fn).locWords frameAt.rsp dst)
      (by simp)
  exact step_def h (dst := dst) (by simp [Backend.defsOf]) (successors_next _ _ _ trivial)
    (fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · simp at hi; subst hi; simp [Instr.plain, Instr.isStraight, Instr.keepsRsp, resNotRsp]
      · exact moveTo_plain _ (by decide) (spot_not_rsp dstOk) i hi)
    (by rw [execStraight_append, lea, Option.bind_some]; exact ran) writes
    (h.writesDst (by simp [Backend.defsOf])) holds

/-- A load of a width loads that many bytes into the register. -/
theorem exec_loadInstr (width : Width) (d : Reg) (m : Mem) {state : MachState} {value : BitVec 64}
    (rip : BitVec 64) (load : state.load width.bytes m = some value) :
    execPlain state rip (loadInstr width d m) = some { state.setReg d value with rip } := by
  cases width <;> simp_all [loadInstr, execPlain, Width.bytes]

/-- A store of a width stores that many bytes of the register. -/
theorem exec_storeInstr (width : Width) (m : Mem) (s : Reg) {state : MachState}
    {value : BitVec 64} {addr : Nat} (rip : BitVec 64) (held : state.regs s = some value)
    (at_ : state.addr m = some addr) (writable : state.mem.writable addr width.bytes = true) :
    execPlain state rip (storeInstr width m s) =
      some { state.stored width.bytes addr value with rip } := by
  cases width <;> simp_all [storeInstr, execPlain, Width.bytes, MachState.store,
    MachState.storeAt_some]

/-- The address `[base + offset]` the machine computes is Lin's effective address. -/
theorem addr_effective {state : MachState} {base : Reg} {word : BitVec 64} (offset : Nat)
    (held : state.regs base = some word) :
    state.addr { base, disp := (offset : Int) } = some (effectiveAddr word offset) := by
  simp [MachState.addr, held, effectiveAddr]

/-- **The pattern of `load` simulates Lin's step.** -/
theorem step_load {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {width : Width}
    {addr : Lin.Operand (Loc Reg)} {offset : Nat} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.load dst width addr offset) pat) {value : BitVec 64}
    (load : loadWord 64 lin.mem width.bytes (effectiveAddr (addr.eval lin.vals) offset) =
      some value) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst value } mach' := by
  have selected := h.selected
  simp only [selectInstr, bind, Except.bind, pure, Except.pure] at selected
  split at selected
  · cases selected
  rename_i disp hdisp
  obtain ⟨rfl, -⟩ := SelCtx.disp_ok hdisp
  simp only [Except.ok.injEq] at selected; subst selected
  have dstOk := h.defOk (loc := dst) (by simp [Backend.defsOf])
  obtain ⟨inRes, resNotRsp⟩ := resultReg_spot dstOk
  -- the address into a register, then the load into the result register
  obtain ⟨loaded, runAddr, addrHeld, writesAddr, -⟩ := run_toReg .r11 ((SelCtx.ofFn fn).src addr)
    (h.srcValue addr fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs])
  have memSame := writesAddr.mem_eq
  have machLoad : loaded.load width.bytes
      { base := (toReg .r11 ((SelCtx.ofFn fn).src addr)).reg, disp := (offset : Int) } =
      some value := by
    simp only [MachState.load, addr_effective offset addrHeld, Option.bind_eq_bind,
      Option.bind_some]
    have view : MemView lin.mem loaded.mem ((frameAt).hidden (SelCtx.ofFn fn).frame) := by
      rw [memSame]; exact h.agrees.mem
    rw [view.loadAt (writesAddr.defined h.agrees.defined) load]
    rfl
  obtain ⟨next, ran, holds, writes⟩ := run_result h.agrees.inFrame dstOk (value := value)
    (writesAddr.trans (Writes.setRegRip loaded (resultReg ((SelCtx.ofFn fn).spot dst)) value
      loaded.rip)) (by simp [resNotRsp.symm]) (resultReg ((SelCtx.ofFn fn).spot dst))
      (by simp [MachState.setReg])
  replace writes := writes.mono (regs' := [.r10, .r11] ++ locRegs dst) (fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with (rfl | rfl) | hr
    · simp
    · exact inRes
    · exact List.mem_append_right _ hr) (words' := (SelCtx.ofFn fn).locWords frameAt.rsp dst)
      (by simp)
  exact step_def h (dst := dst) (by simp [Backend.defsOf]) (successors_next _ _ _ trivial)
    (fun i hi => by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | rfl) | hi
      · exact toReg_plain _ (by decide) i hi
      · cases width <;> simp [loadInstr, Instr.plain, Instr.isStraight, Instr.keepsRsp, resNotRsp]
      · exact moveTo_plain _ (by decide) (spot_not_rsp dstOk) i hi)
    (by
      rw [execStraight_append, execStraight_append, runAddr, Option.bind_some]
      simp only [execStraight, exec_loadInstr width _ _ loaded.rip machLoad, Option.bind_some]
      exact ran)
    writes (h.writesDst (by simp [Backend.defsOf])) holds

/-- The register `toReg` brings an operand selection accepts into is its own or the scratch
register. -/
theorem toReg_src_reg {fn : Lin.Fn (Loc Reg)} (scratch : Reg) (op : Lin.Operand (Loc Reg))
    (ok : ∀ loc, op = .loc loc → locOk fn loc = true) :
    (toReg scratch ((SelCtx.ofFn fn).src op)).reg = scratch ∨
      ∃ r, op = .loc (.reg r) ∧ (toReg scratch ((SelCtx.ofFn fn).src op)).reg = r ∧
        locOk fn (.reg r) = true := by
  rcases op with (r | n) | value
  · exact .inr ⟨r, rfl, rfl, ok _ rfl⟩
  all_goals exact .inl rfl

/-- A spill slot of the frame is private to it. -/
theorem spill_private {fn : Lin.Fn (Loc Reg)} (frameAt : FrameAt) {n : Nat}
    (ok : n < fn.stackSlots) :
    frameAt.Private (SelCtx.ofFn fn).frame (frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n) := by
  have := spill_fits fn ok
  exact ⟨by omega, by omega⟩

/-- An operand the instruction reads names a location selection accepts, so not a scratch
register. -/
theorem StepAt.operandOk {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) (op : Lin.Operand (Loc Reg))
    (mem : ∀ loc, op = .loc loc → loc ∈ Backend.usesOf instr) :
    ∀ loc, op = .loc loc → locOk fn loc = true :=
  fun loc e => (h.reads (mem loc e)).2

/-- An operand selection accepts is not in the scratch registers. -/
theorem operand_not_scratch {fn : Lin.Fn (Loc Reg)} {op : Lin.Operand (Loc Reg)}
    (ok : ∀ loc, op = .loc loc → locOk fn loc = true) :
    ∀ r, op = .loc (.reg r) → r ∉ [Reg.r10, .r11] := by
  intro r e; have := locOk_reg (ok _ e); simp [this.2.2.1, this.2.2.2]

/-- **The pattern of `store` simulates Lin's step.** -/
theorem step_store {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {width : Width}
    {addr : Lin.Operand (Loc Reg)} {offset : Nat} {src : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.store width addr offset src) pat) {linMem : Memory}
    (store : storeWord lin.mem width.bytes (effectiveAddr (addr.eval lin.vals) offset)
      (src.eval lin.vals) = some linMem) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt { lin with pc := lin.pc + 1, mem := linMem } mach' := by
  have selected := h.selected
  simp only [selectInstr, bind, Except.bind, pure, Except.pure] at selected
  split at selected
  · cases selected
  rename_i disp hdisp
  obtain ⟨rfl, -⟩ := SelCtx.disp_ok hdisp
  simp only [Except.ok.injEq] at selected; subst selected
  have addrOk := h.operandOk addr fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs]
  have srcOk := h.operandOk src fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs]
  have inFrame := h.agrees.inFrame
  -- the address into `r11` or its register, the word into `r10` or its register
  obtain ⟨m1, runAddr, addrHeld, writesAddr, -⟩ := run_toReg .r11 ((SelCtx.ofFn fn).src addr)
    (h.srcValue addr fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs])
  have srcHeld : m1.srcValue ((SelCtx.ofFn fn).src src) = some (src.eval lin.vals) := by
    rw [srcValue_kept inFrame writesAddr (by decide) srcOk
      (fun r e => by have := operand_not_scratch srcOk r e; simp_all) rfl]
    exact h.srcValue src fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs]
  obtain ⟨m2, runSrc, valueHeld, writesSrc, -⟩ := run_toReg .r10 _ srcHeld
  have addrHeld' : m2.regs (toReg .r11 ((SelCtx.ofFn fn).src addr)).reg =
      some (addr.eval lin.vals) := by
    rw [writesSrc.regs _ (by
      rcases toReg_src_reg (fn := fn) .r11 addr addrOk with e | ⟨r, e, e', _⟩
      · rw [e]; decide
      · rw [e']; have := operand_not_scratch addrOk r e; simp_all)]
    exact addrHeld
  have writes := writesAddr.trans writesSrc
  -- the machine agrees with Lin before the store, which then keeps agreement
  have before : Agrees (SelCtx.ofFn fn) frameAt lin m2 :=
    h.agrees.of_writes writes (by decide) (by simp [calleeSaved]) (by simp) rfl rfl
      fun loc live => by
        rw [← h.agrees.live loc live]
        exact spotValue_kept inFrame writes (by decide)
          (live_locOk (select_ok h.sel) live)
          (fun r e => by
            have := locOk_reg (e ▸ live_locOk (select_ok h.sel) live); simp [this.2.2.1, this.2.2.2])
          (fun n _ w hw => by simp at hw)
  obtain ⟨writable, after⟩ := before.of_linStore (lin' := { lin with pc := lin.pc + 1, mem := linMem })
    store rfl rfl m2.rip fun loc live => by
      -- a live location after the store was live before it, and the store misses its spot
      rcases (liveAt (select_ok h.sel) h.get).after (lin.pc + 1)
        (by simp [successors_next _ _ (Lin.Instr.store width addr offset src) trivial]) loc live
        with isDef | live'
      · simp [Backend.defsOf] at isDef
      rw [← before.live loc live']
      cases loc with
      | reg r => rfl
      | stack n =>
        have ok := live_locOk (select_ok h.sel) live'
        simp only [locOk, decide_eq_true_eq] at ok
        exact before.load_linStore store (spill_private frameAt ok)
  refine ⟨_, ?_, after⟩
  rw [h.next]
  refine codeSteps_keepsRsp instrs (fun i hi => ?_) (fun i hi => ?_) h.at_
    ⟨frameAt.rsp, h.agrees.rsp, h.agrees.stackWritable.1, by have := h.agrees.frameTop; omega⟩ ?_
  rotate_left 2
  · rw [execStraight_append, execStraight_append, runAddr, Option.bind_some, runSrc,
      Option.bind_some]
    simp only [execStraight, exec_storeInstr width _ _ m2.rip valueHeld
      (addr_effective offset addrHeld') writable, Option.bind_some]
  all_goals
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · have := toReg_plain _ (by decide : Reg.r11 ≠ .rsp) i hi; simp_all [Instr.plain]
    · have := toReg_plain _ (by decide : Reg.r10 ≠ .rsp) i hi; simp_all [Instr.plain]
    · cases width <;> simp [storeInstr, Instr.isStraight, Instr.keepsRsp]

/-! ## Labels, jumps and ticks -/

/-- A pattern that writes only scratch registers keeps agreement across a Lin step that writes no
location and goes to a successor. -/
theorem agrees_flow {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin lin' : Lin.State (Loc Reg) 64} {mach mach' : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} {regs : List Reg} (h : StepAt fn instrs frameAt lin mach instr pat)
    (noDefs : Backend.defsOf instr = [])
    (succ : lin'.pc ∈ Backend.successors (SelCtx.ofFn fn).live.code lin.pc (instrIndex instr))
    (vals : lin'.vals = lin.vals) (mem : lin'.mem = lin.mem) (world : lin'.world = lin.world)
    (writes : Writes regs [] mach mach') (scratch : ∀ r ∈ regs, r = .r10 ∨ r = .r11) :
    Agrees (SelCtx.ofFn fn) frameAt lin' mach' :=
  agrees_step h.sel h.agrees h.get succ mem world writes
    ⟨(fun e => by rcases scratch _ e with e | e <;> cases e),
      (fun r hr => .inr (.inl (by rcases scratch r hr with rfl | rfl <;> decide))),
      (fun r hr callee => by rcases scratch r hr with rfl | rfl <;> simp [calleeSaved] at callee),
      (fun w hw => by simp at hw)⟩
    (by simp [noDefs]) (fun loc _ => by rw [vals])

/-- The bound on `rsp` at the start of a pattern. -/
theorem StepAt.bound {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) :
    ∃ r, mach.regs .rsp = some r ∧ frameAt.low ≤ r.toNat ∧ r.toNat ≤ frameAt.top :=
  ⟨frameAt.rsp, h.agrees.rsp, h.agrees.stackWritable.1, by have := h.agrees.frameTop; omega⟩

/-- **The pattern of a label simulates Lin's step.** -/
theorem step_label {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {l : Nat} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.label l) pat) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt { lin with pc := lin.pc + 1 } mach' := by
  have selected := h.selected
  simp only [selectInstr, Except.ok.injEq] at selected; subst selected
  have at0 : instrs[patternStart fn lin.pc]? = some (.label l) := by simpa using h.at_ 0 (by simp)
  refine ⟨mach, .step _ _ { pc := patternStart fn lin.pc + 1, state := mach } _ _ h.bound
    (by simp [stepCode, at0]) (by rw [h.next]; exact .refl _ _), ?_⟩
  exact agrees_flow h rfl (by simp [successors_next _ _ (Lin.Instr.label l) trivial]) rfl rfl rfl
    (Writes.refl mach) (by simp)

/-- **The pattern of a tick, which is empty, simulates Lin's step.** -/
theorem step_tick {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {n : Nat} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.tick n) pat) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt { lin with pc := lin.pc + 1, cost := lin.cost + n } mach' := by
  have selected := h.selected
  simp only [selectInstr, Except.ok.injEq] at selected; subst selected
  refine ⟨mach, by rw [h.next]; exact .refl _ _, ?_⟩
  exact agrees_flow h rfl (by simp [successors_next _ _ (Lin.Instr.tick n) trivial]) rfl rfl rfl
    (Writes.refl mach) (by simp)

/-- A jump lands where Lin's jump goes. -/
theorem stepCode_jmp {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {l : Nat}
    (named : l ∈ instrLabels instr) {q : Nat} (found : Lin.findLabel fn.code l = some q)
    {i : Nat} (at_ : instrs[i]? = some (.jmp l)) (state : MachState) :
    stepCode instrs i state = some { pc := patternStart fn q, state } := by
  simp [stepCode, at_, labelIndex_lin h.sel h.get named found]

/-- The successors of a jump include its target. -/
theorem target_successor {fn : Lin.Fn (Loc Reg)} {l q : Nat}
    (found : Lin.findLabel fn.code l = some q) :
    q ∈ (Lin.findLabel (SelCtx.ofFn fn).live.code l).toList := by
  simp [SelCtx.ofFn, liveInfo, findLabel_instrIndex, found]

/-- **A pattern that is one jump simulates Lin's jump.** -/
theorem step_jump {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {l : Nat}
    (shape : pat = [.jmp l]) (named : l ∈ instrLabels instr) (noDefs : Backend.defsOf instr = [])
    (succs : (Lin.findLabel (SelCtx.ofFn fn).live.code l).toList ⊆
      Backend.successors (SelCtx.ofFn fn).live.code lin.pc (instrIndex instr)) {q : Nat}
    (found : Lin.findLabel fn.code l = some q) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn q) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt { lin with pc := q } mach' := by
  subst shape
  refine ⟨mach, .step _ _ _ _ _ h.bound
    (stepCode_jmp h named found (by simpa using h.at_ 0 (by simp)) mach) (.refl _ _), ?_⟩
  exact agrees_flow h noDefs (succs (target_successor found)) rfl rfl rfl (Writes.refl mach)
    (by simp)

/-- **The pattern of a jump simulates Lin's step.** -/
theorem step_jmp {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {l : Nat} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.jmp l) pat) {q : Nat}
    (found : Lin.findLabel fn.code l = some q) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn q) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt { lin with pc := q } mach' := by
  have selected := h.selected
  simp only [selectInstr, Except.ok.injEq] at selected
  exact step_jump h selected.symm (by simp [instrLabels]) rfl
    (by simp [Backend.successors, instrIndex]) found

/-- The code of a conditional jump's pattern before its `jcc`: plain code that runs from `mach` to
`mid`, writing only the scratch registers, and leaves flags under which `jcc c` decides `taken`.
This is proof-only evidence. -/
structure CondRan (pre : List Instr) (mach mid : MachState) (c : Cond) (taken : Bool) : Prop where
  /-- every instruction is plain -/
  plain : ∀ i ∈ pre, i.plain = true
  /-- the code runs to `mid` -/
  ran : execStraight pre mach = some mid
  /-- only the scratch registers are written -/
  writes : ∃ regs, Writes regs [] mach mid ∧ ∀ r ∈ regs, r = .r10 ∨ r = .r11
  /-- the flags decide the jump -/
  holds : c.eval mid.flags = some taken

/-- Lin's conditional branch from `lin` to `lin'` at an instruction that names label `l`: it goes
to the label when `taken` holds and falls through otherwise, writes no location and changes
nothing else. This is proof-only evidence. -/
structure CondBranch (fn : Lin.Fn (Loc Reg)) (lin lin' : Lin.State (Loc Reg) 64)
    (instr : Lin.Instr (Loc Reg)) (l : Nat) (taken : Bool) : Prop where
  /-- the instruction names the label -/
  named : l ∈ instrLabels instr
  /-- it writes no location -/
  noDefs : Backend.defsOf instr = []
  /-- its successors are the next instruction and the label -/
  succs : Backend.successors (SelCtx.ofFn fn).live.code lin.pc (instrIndex instr) =
    (lin.pc + 1) :: (Lin.findLabel (SelCtx.ofFn fn).live.code l).toList
  /-- Lin goes to the label exactly when the branch is taken -/
  target : if taken then Lin.findLabel fn.code l = some lin'.pc else lin'.pc = lin.pc + 1
  /-- the words, the memory and the events are kept -/
  same : lin'.vals = lin.vals ∧ lin'.mem = lin.mem ∧ lin'.world = lin.world

/-- **A conditional jump simulates Lin's branch.** When the pattern is straight code that writes
only scratch registers and leaves the flags so that `jcc c l` takes the branch exactly when Lin
does, the pattern goes where Lin goes. -/
theorem step_cond {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin lin' : Lin.State (Loc Reg) 64} {mach mid : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat pre : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {l : Nat} {c : Cond}
    {taken : Bool} (shape : pat = pre ++ [.jcc c l]) (ran : CondRan pre mach mid c taken)
    (branch : CondBranch fn lin lin' instr l taken) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn lin'.pc) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt lin' mach' := by
  obtain ⟨plain, ran, ⟨regs, writes, scratch⟩, holds⟩ := ran
  obtain ⟨named, noDefs, succs, target, vals, mem, world⟩ := branch
  subst shape
  have noRsp : Reg.rsp ∉ regs := fun e => by rcases scratch _ e with e | e <;> cases e
  have atJcc : instrs[patternStart fn lin.pc + pre.length]? = some (.jcc c l) := by
    simpa using h.at_ pre.length (by simp)
  have first := codeSteps_keepsRsp instrs (start := patternStart fn lin.pc)
    (fun i hi => by have := plain i hi; simp_all [Instr.plain])
    (fun i hi => by have := plain i hi; simp_all [Instr.plain])
    (fun i hi => by
      have := h.at_ i (by simp; omega)
      rwa [List.getElem_append_left hi] at this)
    h.bound ran
  have midBound : ∃ r, mid.regs .rsp = some r ∧ frameAt.low ≤ r.toNat ∧ r.toNat ≤ frameAt.top := by
    obtain ⟨r, hr, low, high⟩ := h.bound; exact ⟨r, (writes.regs _ noRsp).trans hr, low, high⟩
  refine ⟨mid, first.trans (.step _ _ { pc := patternStart fn lin'.pc, state := mid } _ _ midBound
    ?_ (.refl _ _)), ?_⟩
  · cases taken
    · simp only [Bool.false_eq_true, ite_false] at target
      have := h.next; simp only [List.length_append, List.length_singleton] at this
      simp [stepCode, atJcc, holds, target, this, Nat.add_assoc]
    · simp only [ite_true] at target
      simp [stepCode, atJcc, holds, labelIndex_lin h.sel h.get named target]
  · refine agrees_flow h noDefs ?_ vals mem world writes scratch
    rw [succs]
    cases taken
    · simp only [Bool.false_eq_true, ite_false] at target; simp [target]
    · simp only [ite_true] at target; exact List.mem_cons_of_mem _ (target_successor target)

/-- `test r, r` sets the zero flag exactly when `r` holds zero. -/
theorem testRR_ne (value : BitVec 64) :
    Cond.ne.eval (resultFlags (value &&& value) false false) = some (decide (value ≠ 0)) := by
  simp only [Cond.eval, resultFlags, BitVec.and_self, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.some.injEq]
  cases h : value == 0#64 <;> simp_all [beq_iff_eq]

/-- **The pattern of `jnz` simulates Lin's step.** -/
theorem step_jnz {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {cond : Lin.Operand (Loc Reg)} {l : Nat}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach (.jnz cond l) pat) {next : Nat}
    (taken : cond.eval lin.vals ≠ 0 → Lin.findLabel fn.code l = some next)
    (fallen : cond.eval lin.vals = 0 → next = lin.pc + 1) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn next) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt { lin with pc := next } mach' := by
  have selected := h.selected
  have succs : Backend.successors (SelCtx.ofFn fn).live.code lin.pc (instrIndex (.jnz cond l)) =
      (lin.pc + 1) :: (Lin.findLabel (SelCtx.ofFn fn).live.code l).toList := by
    simp [Backend.successors, instrIndex]
  cases cond with
  | imm value =>
    simp only [selectInstr, SelCtx.src, Except.ok.injEq] at selected
    have word : (BitVec.ofNat 64 value = 0) ↔ wordOf value = 0 := by
      rw [← ofNat_wordOf]; constructor
      · intro e; have := congrArg BitVec.toNat e; simpa [wordOf] using this
      · intro e; rw [e]; rfl
    split at selected
    · -- the condition is zero: no code, and Lin falls through
      rename_i zero
      subst selected
      have pcNext := fallen (by simpa [Lin.Operand.eval] using word.mpr zero)
      refine ⟨mach, by rw [pcNext, h.next]; exact .refl _ _, ?_⟩
      exact agrees_flow h rfl (by rw [succs, pcNext]; simp) rfl rfl rfl (Writes.refl mach)
        (by simp)
    · rename_i nonzero
      exact step_jump h selected.symm (by simp [instrLabels]) rfl (by rw [succs]; simp)
        (taken (by simpa [Lin.Operand.eval] using mt word.mp nonzero))
  | loc loc =>
    simp only [selectInstr, SelCtx.src, Except.ok.injEq] at selected
    have value := h.srcValue (.loc loc) fun loc' e => by
      cases e; simp [Backend.usesOf, Backend.operandLocs]
    obtain ⟨m1, run, held, writes, -⟩ := run_toReg .r11 (.loc ((SelCtx.ofFn fn).spot loc)) value
    have test : execStraight [.testRR (toReg .r11 (.loc ((SelCtx.ofFn fn).spot loc))).reg
        (toReg .r11 (.loc ((SelCtx.ofFn fn).spot loc))).reg] m1 =
        some { m1 with flags := resultFlags ((Lin.Operand.loc loc).eval lin.vals &&&
          (Lin.Operand.loc loc).eval lin.vals) false false, rip := m1.rip } := by
      simp [execStraight, execPlain, held]
    refine step_cond h (lin' := { lin with pc := next })
      (pre := (toReg .r11 (.loc ((SelCtx.ofFn fn).spot loc))).code ++
        [.testRR (toReg .r11 (.loc ((SelCtx.ofFn fn).spot loc))).reg
          (toReg .r11 (.loc ((SelCtx.ofFn fn).spot loc))).reg])
      (mid := { m1 with flags := resultFlags ((Lin.Operand.loc loc).eval lin.vals &&&
          (Lin.Operand.loc loc).eval lin.vals) false false, rip := m1.rip })
      (by rw [← selected]; simp)
      ⟨fun i hi => ?_, by rw [execStraight_append, run, Option.bind_some, test],
        ⟨_, writes.trans (Writes.ripFlags _ _ _), by simp⟩, testRR_ne _⟩
      ⟨by simp [instrLabels], rfl, succs, ?_, rfl, rfl, rfl⟩
    · simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact toReg_plain _ (by decide) i hi
      · simp [Instr.plain, Instr.isStraight, Instr.keepsRsp]
    · by_cases zero : (Lin.Operand.loc loc).eval lin.vals = 0
      · simp [zero, fallen zero]
      · simp only [zero, ne_eq, not_false_eq_true, decide_true, ite_true]; exact taken zero

/-- Two operands brought into registers for a comparison or an operation: the left into `r11`
or its register, the right into `r10`, its register or an immediate, both holding Lin's words, and
nothing written but the scratch registers. -/
theorem run_operands {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat)
    (lhs rhs : Lin.Operand (Loc Reg)) (lhsUsed : ∀ loc, lhs = .loc loc → loc ∈ Backend.usesOf instr)
    (rhsUsed : ∀ loc, rhs = .loc loc → loc ∈ Backend.usesOf instr) :
    ∃ m1 m2, execStraight (toReg .r11 ((SelCtx.ofFn fn).src lhs)).code mach = some m1 ∧
      execStraight (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).code m1 = some m2 ∧
      m2.regs (toReg .r11 ((SelCtx.ofFn fn).src lhs)).reg = some (lhs.eval lin.vals) ∧
      (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).operand.value m2 = some (rhs.eval lin.vals) ∧
      Writes [.r11, .r10] [] mach m2 ∧ m2.flags = mach.flags := by
  have lhsOk := h.operandOk lhs lhsUsed
  have rhsOk := h.operandOk rhs rhsUsed
  obtain ⟨m1, run1, held1, writes1, flags1⟩ :=
    run_toReg .r11 ((SelCtx.ofFn fn).src lhs) (h.srcValue lhs lhsUsed)
  have rhsHeld : m1.srcValue ((SelCtx.ofFn fn).src rhs) = some (rhs.eval lin.vals) := by
    rw [srcValue_kept h.agrees.inFrame writes1 (by decide) rhsOk
      (fun r e => by have := operand_not_scratch rhsOk r e; simp_all) rfl]
    exact h.srcValue rhs rhsUsed
  obtain ⟨m2, run2, held2, writes2, flags2⟩ := run_toAluSrc .r10 _ rhsHeld
  refine ⟨m1, m2, run1, run2, ?_, held2, writes1.trans writes2, flags2.trans flags1⟩
  rw [writes2.regs _ (by
    rcases toReg_src_reg (fn := fn) .r11 lhs lhsOk with e | ⟨r, e, e', _⟩
    · rw [e]; decide
    · rw [e']; have := operand_not_scratch lhsOk r e; simp_all)]
  exact held1

theorem toAluSrc_plain_r10 (src : Src) : ∀ i ∈ (toAluSrc .r10 src).code, i.plain = true :=
  toAluSrc_plain src (by decide)

theorem toReg_plain_r11 (src : Src) : ∀ i ∈ (toReg .r11 src).code, i.plain = true :=
  toReg_plain src (by decide)

/-- The left operand's register is not `rsp`. -/
theorem toReg_not_rsp {fn : Lin.Fn (Loc Reg)} (op : Lin.Operand (Loc Reg))
    (ok : ∀ loc, op = .loc loc → locOk fn loc = true) :
    (toReg .r11 ((SelCtx.ofFn fn).src op)).reg ≠ .rsp := by
  rcases toReg_src_reg (fn := fn) .r11 op ok with e | ⟨r, e, e', rok⟩
  · rw [e]; decide
  · rw [e']; exact (locOk_reg rok).1

/-- **The pattern of `jcmp` simulates Lin's step.** -/
theorem step_jcmp {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {cmp : Lin.Cmp}
    {lhs rhs : Lin.Operand (Loc Reg)} {l : Nat} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.jcmp cmp lhs rhs l) pat) {next : Nat}
    (taken : cmp.eval (lhs.eval lin.vals) (rhs.eval lin.vals) = true →
      Lin.findLabel fn.code l = some next)
    (fallen : cmp.eval (lhs.eval lin.vals) (rhs.eval lin.vals) = false → next = lin.pc + 1) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn next) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt { lin with pc := next } mach' := by
  have selected := h.selected
  simp only [selectInstr, Except.ok.injEq] at selected
  have used : ∀ op : Lin.Operand (Loc Reg), (op = lhs ∨ op = rhs) →
      ∀ loc, op = .loc loc → loc ∈ Backend.usesOf (Lin.Instr.jcmp cmp lhs rhs l) := by
    rintro op (rfl | rfl) loc rfl <;> simp [Backend.usesOf, Backend.operandLocs]
  obtain ⟨m1, m2, run1, run2, lhsHeld, rhsHeld, writes, -⟩ :=
    run_operands h lhs rhs (used lhs (.inl rfl)) (used rhs (.inr rfl))
  let x := lhs.eval lin.vals
  let y := rhs.eval lin.vals
  have compare := exec_aluInstr .cmp _ _ m2.rip lhsHeld rhsHeld
  refine step_cond h (lin' := { lin with pc := next }) (l := l) (c := condOfCmp cmp)
    (pre := (toReg .r11 ((SelCtx.ofFn fn).src lhs)).code ++
      (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).code ++
      [aluInstr .cmp (toReg .r11 ((SelCtx.ofFn fn).src lhs)).reg
        (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).operand])
    (mid := { m2 with flags := (AluOp.eval .cmp x y).flags, rip := m2.rip })
    (by rw [← selected]; simp)
    ⟨fun i hi => ?_, by
      rw [execStraight_append, execStraight_append, run1, Option.bind_some, run2,
        Option.bind_some]; simp only [execStraight, compare, Option.bind_some]; rfl,
      ⟨_, writes.trans (Writes.ripFlags _ _ _), by simp⟩, cmp_flags cmp x y⟩
    ⟨by simp [instrLabels], rfl, by simp [Backend.successors, instrIndex], ?_, rfl, rfl, rfl⟩
  · simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact toReg_plain_r11 _ i hi
    · exact toAluSrc_plain_r10 _ i hi
    · have := toReg_not_rsp lhs (h.operandOk lhs (used lhs (.inl rfl)))
      cases (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).operand <;>
        simp [aluInstr, Instr.plain, Instr.isStraight, Instr.keepsRsp, this]
  · cases e : cmp.eval x y
    · simp [fallen e]
    · simp only [ite_true]; exact taken e

/-! ## Binary operations -/

/-- What running the pattern of a binary operation that falls through gives: the result in the
destination's spot, the scratch registers and the destination written, and every instruction
plain. This is proof-only evidence. -/
structure BinRan (fn : Lin.Fn (Loc Reg)) (frameAt : FrameAt) (pc : Nat) (mach : MachState)
    (pat : List Instr) (dst : Loc Reg) (extra : List Reg) (value : BitVec 64) : Prop where
  /-- the pattern runs straight through -/
  ran : ∃ next, execStraight pat mach = some next ∧
    next.spotValue ((SelCtx.ofFn fn).spot dst) = some value ∧
    Writes (extra ++ [.r10, .r11] ++ locRegs dst) ((SelCtx.ofFn fn).locWords frameAt.rsp dst) mach
      next ∧
    ∀ r ∈ extra, Loc.reg r = dst ∨ (SelCtx.ofFn fn).live.regLiveAfter pc r = false ∨
      next.regs r = mach.regs r
  /-- every instruction is plain -/
  plain : ∀ i ∈ pat, i.plain = true

/-- The facts about the operands of a binary operation at the start of its pattern. -/
theorem StepAt.binOperands {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat) :
    (∀ loc, lhs = .loc loc → loc ∈ Backend.usesOf (Lin.Instr.bin dst op lhs rhs)) ∧
      (∀ loc, rhs = .loc loc → loc ∈ Backend.usesOf (Lin.Instr.bin dst op lhs rhs)) ∧
      locOk fn dst = true :=
  ⟨fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs],
    fun loc e => by simp [Backend.usesOf, e, Backend.operandLocs],
    h.defOk (by simp [Backend.defsOf])⟩

/-- The left operand moved into a register and an ALU operation applied with the right operand,
when the register is not `r10` and the right operand does not read it. -/
theorem run_aluCore {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat)
    (lhs rhs : Lin.Operand (Loc Reg)) (lhsUsed : ∀ loc, lhs = .loc loc → loc ∈ Backend.usesOf instr)
    (rhsUsed : ∀ loc, rhs = .loc loc → loc ∈ Backend.usesOf instr) (t : Reg) (t10 : t ≠ .r10)
    (tRsp : t ≠ .rsp) (rhsNot : ∀ r, rhs = .loc (.reg r) → r ≠ t) (aluOp : AluOp) {value : BitVec 64}
    (computes : (aluOp.eval (lhs.eval lin.vals) (rhs.eval lin.vals)).value = some value) :
    ∃ m, execStraight (moveTo .r11 (.reg t) ((SelCtx.ofFn fn).src lhs) ++
        (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).code ++
        [aluInstr aluOp t (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).operand]) mach = some m ∧
      m.regs t = some value ∧ Writes [t, .r10, t] [] mach m := by
  have rhsOk := h.operandOk rhs rhsUsed
  obtain ⟨m1, run1, held1, writes1, -⟩ := run_moveTo_reg .r11 t _ (h.srcValue lhs lhsUsed)
  have rhsHeld : m1.srcValue ((SelCtx.ofFn fn).src rhs) = some (rhs.eval lin.vals) := by
    rw [← h.srcValue rhs rhsUsed]
    cases rhs with
    | imm _ => rfl
    | loc loc =>
      cases loc with
      | reg r => exact writes1.regs r (by simpa using rhsNot r rfl)
      | stack n =>
        have := (rhsOk _ rfl); simp only [locOk, decide_eq_true_eq] at this
        exact spotValue_kept h.agrees.inFrame writes1 (by simpa using tRsp.symm) (rhsOk _ rfl) (by simp) (fun _ _ w hw => by simp at hw)
  obtain ⟨m2, run2, held2, writes2, -⟩ := run_toAluSrc .r10 _ rhsHeld
  have held1' : m2.regs t = some (lhs.eval lin.vals) := by
    rw [writes2.regs t (by simpa using t10)]; exact held1
  let flags : Flags := (aluOp.eval (lhs.eval lin.vals) (rhs.eval lin.vals)).flags
  have writes3 : Writes [t] [] m2 { m2.setReg t value with flags, rip := m2.rip } :=
    ((Writes.setReg m2 t value).trans (Writes.ripFlags _ m2.rip flags)).mono (by simp) (by simp)
  refine ⟨{ m2.setReg t value with flags, rip := m2.rip }, ?_, ?_,
    (writes1.trans writes2).trans writes3⟩
  · rw [execStraight_append, execStraight_append, run1, Option.bind_some, run2, Option.bind_some]
    simp only [execStraight, exec_aluInstr aluOp t _ m2.rip held1' held2, computes,
      Option.bind_some]
    rfl
  · simp [MachState.setReg]

theorem aluInstr_plain (op : AluOp) {t : Reg} (operand : AluSrc) (ht : t ≠ .rsp) :
    (aluInstr op t operand).plain = true := by
  cases operand <;> simp [aluInstr, Instr.plain, Instr.isStraight, Instr.keepsRsp, ht]

/-- The finishing store of a pattern is plain. -/
theorem finish_plain {fn : Lin.Fn (Loc Reg)} {dst : Loc Reg} (ok : locOk fn dst = true) (s : Reg) :
    ∀ i ∈ moveTo .r11 ((SelCtx.ofFn fn).spot dst) (.loc (.reg s)), i.plain = true :=
  moveTo_plain _ (by decide) (spot_not_rsp ok)

/-- **The ALU pattern computes Lin's operation into the destination.** -/
theorem bin_alu {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat) {aluOp : AluOp}
    (hop : aluOpOf op = some aluOp)
    (shape : pat = selectAlu aluOp ((SelCtx.ofFn fn).spot dst) ((SelCtx.ofFn fn).src lhs)
      ((SelCtx.ofFn fn).src rhs)) :
    BinRan fn frameAt lin.pc mach pat dst [] (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) := by
  obtain ⟨lhsUsed, rhsUsed, dstOk⟩ := h.binOperands
  have rhsOk := h.operandOk rhs rhsUsed
  -- the pattern computes in a register `t`, the destination's or `r11`
  have withTarget : ∀ t : Reg, pat = moveTo .r11 (.reg t) ((SelCtx.ofFn fn).src lhs) ++
      (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).code ++
      [aluInstr aluOp t (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).operand] ++
      moveTo .r11 ((SelCtx.ofFn fn).spot dst) (.loc (.reg t)) → t ≠ .r10 → t ≠ .rsp →
      (∀ r, rhs = .loc (.reg r) → r ≠ t) → t ∈ .r11 :: locRegs dst →
      BinRan fn frameAt lin.pc mach pat dst [] (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) := by
    intro t split t10 tRsp rhsNot tIn
    obtain ⟨m, run, held, writes⟩ := run_aluCore h lhs rhs lhsUsed rhsUsed t t10 tRsp rhsNot aluOp
      (aluOpOf_value op aluOp _ _ hop)
    obtain ⟨next, ran, holds, writes'⟩ := run_result h.agrees.inFrame dstOk writes
      (by simp [tRsp.symm]) t held
    refine ⟨⟨next, by rw [split, execStraight_append, run, Option.bind_some]; exact ran, holds,
      writes'.mono (fun r hr => ?_) (by simp), by simp⟩, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr tIn ⊢
      grind
    · intro i hi
      rw [split] at hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | rfl) | hi
      · exact moveTo_plain _ (by decide) (by simpa using tRsp) i hi
      · exact toAluSrc_plain_r10 _ i hi
      · exact aluInstr_plain _ _ tRsp
      · exact finish_plain dstOk t i hi
  have r11Ok : ∀ r, rhs = .loc (.reg r) → r ≠ .r11 := fun r e => (locOk_reg (rhsOk _ e)).2.2.2
  subst shape
  cases dst with
  | stack n =>
    exact withTarget .r11 (by simp [selectAlu, SelCtx.spot]) (by decide) (by decide) r11Ok (by simp)
  | reg d =>
    by_cases reads : ((SelCtx.ofFn fn).src rhs).reads (.reg d) = true
    · exact withTarget .r11 (by simp [selectAlu, SelCtx.spot, reads]) (by decide) (by decide)
        r11Ok (by simp)
    · have dOk := locOk_reg dstOk
      refine withTarget d (by simp [selectAlu, SelCtx.spot, reads]) dOk.2.2.1 dOk.1
        (fun r e => ?_) (by simp [locRegs])
      intro same; subst same
      simp [e, SelCtx.src, SelCtx.spot, Src.reads] at reads

/-- A word computed into `r11` by straight code that writes only scratch registers, then stored
to the destination, is what `BinRan` asks. -/
theorem binRan_r11 {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach m : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat pre : List Instr} {regs : List Reg}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat)
    (shape : pat = pre ++ moveTo .r11 ((SelCtx.ofFn fn).spot dst) (.loc (.reg .r11)))
    (plain : ∀ i ∈ pre, i.plain = true) (run : execStraight pre mach = some m)
    (writes : Writes regs [] mach m) (scratch : ∀ r ∈ regs, r = .r10 ∨ r = .r11) {value : BitVec 64}
    (held : m.regs .r11 = some value) :
    BinRan fn frameAt lin.pc mach pat dst [] value := by
  have dstOk := h.binOperands.2.2
  obtain ⟨next, ran, holds, writes'⟩ := run_result h.agrees.inFrame dstOk writes
    (fun e => by rcases scratch _ e with e | e <;> cases e) .r11 held
  refine ⟨⟨next, by rw [shape, execStraight_append, run, Option.bind_some]; exact ran, holds,
    writes'.mono (fun r hr => ?_) (by simp), by simp⟩, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · rcases scratch r hr with rfl | rfl <;> simp
    · simp [hr]
  · intro i hi
    rw [shape] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact plain i hi
    · exact finish_plain dstOk .r11 i hi

/-- **The multiplication pattern computes Lin's product.** -/
theorem bin_mul {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst .mul lhs rhs) pat)
    (shape : pat = selectMul ((SelCtx.ofFn fn).spot dst) ((SelCtx.ofFn fn).src lhs)
      ((SelCtx.ofFn fn).src rhs)) :
    BinRan fn frameAt lin.pc mach pat dst [] (BinOp.eval .mul (lhs.eval lin.vals) (rhs.eval lin.vals)) := by
  obtain ⟨lhsUsed, rhsUsed, dstOk⟩ := h.binOperands
  have rhsOk := h.operandOk rhs rhsUsed
  obtain ⟨m1, run1, held1, writes1, -⟩ := run_moveTo_reg .r11 .r11 _ (h.srcValue lhs lhsUsed)
  have rhsHeld : m1.srcValue ((SelCtx.ofFn fn).src rhs) = some (rhs.eval lin.vals) := by
    rw [srcValue_kept h.agrees.inFrame writes1 (by decide) rhsOk
      (fun r e => by have := operand_not_scratch rhsOk r e; simp_all) rfl]
    exact h.srcValue rhs rhsUsed
  obtain ⟨m2, run2, held2, writes2, -⟩ := run_toReg .r10 _ rhsHeld
  have held1' : m2.regs .r11 = some (lhs.eval lin.vals) := by
    rw [writes2.regs _ (by decide)]; exact held1
  let product := lhs.eval lin.vals * rhs.eval lin.vals
  let overflow := product.toInt != (lhs.eval lin.vals).toInt * (rhs.eval lin.vals).toInt
  let m3 : MachState := { m2.setReg .r11 product with
    flags := { zf := none, sf := none, cf := some overflow, of := some overflow }, rip := m2.rip }
  refine binRan_r11 h (pre := moveTo .r11 (.reg .r11) ((SelCtx.ofFn fn).src lhs) ++
      (toReg .r10 ((SelCtx.ofFn fn).src rhs)).code ++
      [.imulRR .r11 (toReg .r10 ((SelCtx.ofFn fn).src rhs)).reg])
    (by rw [shape]; simp [selectMul, finish]) (fun i hi => ?_)
    (m := m3) (by
      rw [execStraight_append, execStraight_append, run1, Option.bind_some, run2, Option.bind_some]
      simp [execStraight, execPlain, held1', held2, m3, product, overflow])
    (regs := [.r11, .r10, .r11]) ((writes1.trans writes2).trans
      (((Writes.setReg m2 .r11 product).trans (Writes.ripFlags _ _ _)).mono (by simp) (by simp)))
    (by simp) (by simp [m3, MachState.setReg, product, BinOp.eval])
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (hi | hi) | rfl
  · exact moveTo_plain _ (by decide) (by simp) i hi
  · exact toReg_plain _ (by decide) i hi
  · simp [Instr.plain, Instr.isStraight, Instr.keepsRsp]

/-- **The comparison pattern computes Lin's comparison as a word.** -/
theorem bin_setcc {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat) {cond : Cond}
    (hop : condOfBinOp op = some cond)
    (shape : pat = selectSetcc cond ((SelCtx.ofFn fn).spot dst) ((SelCtx.ofFn fn).src lhs)
      ((SelCtx.ofFn fn).src rhs)) :
    BinRan fn frameAt lin.pc mach pat dst [] (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) := by
  obtain ⟨lhsUsed, rhsUsed, dstOk⟩ := h.binOperands
  obtain ⟨m1, m2, run1, run2, lhsHeld, rhsHeld, writes, -⟩ :=
    run_operands h lhs rhs lhsUsed rhsUsed
  have compare := exec_aluInstr .cmp _ _ m2.rip lhsHeld rhsHeld
  -- `setcc` reads the flags `cmp` left and writes Lin's word to `r11`
  obtain ⟨holds, evals, word⟩ : ∃ holds, cond.eval (AluOp.eval .cmp (lhs.eval lin.vals) (rhs.eval lin.vals)).flags = some holds ∧
      (if holds then (1 : BitVec 64) else 0) = op.eval (lhs.eval lin.vals) (rhs.eval lin.vals) := by
    have := condOfBinOp_eval op cond (lhs.eval lin.vals) (rhs.eval lin.vals) hop
    cases e : cond.eval (AluOp.eval .cmp (lhs.eval lin.vals) (rhs.eval lin.vals)).flags with
    | none => simp [e] at this
    | some holds => exact ⟨holds, rfl, by simpa [e] using this⟩
  let m3 : MachState := { m2 with flags := (AluOp.eval .cmp (lhs.eval lin.vals) (rhs.eval lin.vals)).flags, rip := m2.rip }
  refine binRan_r11 h (pre := (toReg .r11 ((SelCtx.ofFn fn).src lhs)).code ++
      (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).code ++
      [aluInstr .cmp (toReg .r11 ((SelCtx.ofFn fn).src lhs)).reg
        (toAluSrc .r10 ((SelCtx.ofFn fn).src rhs)).operand, .setcc cond .r11])
    (by rw [shape]; simp [selectSetcc, finish]) (fun i hi => ?_)
    (m := { m3.setReg .r11 (if holds then 1 else 0) with rip := m3.rip }) (by
      rw [execStraight_append, execStraight_append, run1, Option.bind_some, run2, Option.bind_some]
      have cmpNone : (AluOp.eval .cmp (lhs.eval lin.vals) (rhs.eval lin.vals)).value = none := rfl
      simp only [execStraight, compare, Option.bind_some, cmpNone]
      simp [execPlain, m3, evals])
    (regs := [.r11, .r10, .r11]) ((writes.trans (Writes.ripFlags _ _ _)).trans
      (Writes.setRegRip m3 .r11 _ m3.rip) |>.mono (by simp) (by simp))
    (by simp) (by simp only [MachState.setReg, ite_true]; rw [word])
  have lhsRsp := toReg_not_rsp lhs (h.operandOk lhs lhsUsed)
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with (hi | hi) | rfl | rfl
  · exact toReg_plain_r11 _ i hi
  · exact toAluSrc_plain_r10 _ i hi
  · exact aluInstr_plain _ _ lhsRsp
  · simp [Instr.plain, Instr.isStraight, Instr.keepsRsp]

/-- A shift by an immediate takes the count modulo 64 as Lin's shift does. -/
theorem shiftI_value (sop : ShiftOp) (op : BinOp) (hop : (op = .shl ∧ sop = .shl) ∨
    (op = .shr ∧ sop = .shr)) (value : BitVec 64) (count : Nat) (flags : Flags) :
    (sop.eval value (count % 64 % 64) flags).value = op.eval value (BitVec.ofNat 64 count) := by
  have same : count % 64 % 64 = (BitVec.ofNat 64 count).toNat % 256 % 64 := by simp
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [same]; exact shiftOp_shl value _ flags
  · rw [same]; exact shiftOp_shr value _ flags

/-- **The pattern of a shift by an immediate computes Lin's shift.** -/
theorem bin_shiftI {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs : Lin.Operand (Loc Reg)} {count : Nat} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs (.imm count)) pat) {sop : ShiftOp}
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr))
    (shape : pat = moveTo .r11 (.reg .r11) ((SelCtx.ofFn fn).src lhs) ++
      [.shiftI sop .r11 (count % 64)] ++ finish ((SelCtx.ofFn fn).spot dst)) :
    BinRan fn frameAt lin.pc mach pat dst []
      (op.eval (lhs.eval lin.vals) ((Lin.Operand.imm count).eval lin.vals)) := by
  obtain ⟨lhsUsed, -, dstOk⟩ := h.binOperands
  obtain ⟨m1, run1, held1, writes1, -⟩ := run_moveTo_reg .r11 .r11 _ (h.srcValue lhs lhsUsed)
  refine binRan_r11 h (pre := moveTo .r11 (.reg .r11) ((SelCtx.ofFn fn).src lhs) ++
      [.shiftI sop .r11 (count % 64)])
    (by rw [shape]; simp [finish]) (fun i hi => ?_)
    (m := { m1.setReg .r11 (sop.eval (lhs.eval lin.vals) (count % 64 % 64) m1.flags).value with flags := (sop.eval (lhs.eval lin.vals) (count % 64 % 64) m1.flags).flags, rip := m1.rip }) (by
      rw [execStraight_append, run1, Option.bind_some]
      simp [execStraight, execPlain, held1])
    (regs := [.r11, .r11]) (writes1.trans
      (((Writes.setReg m1 .r11 _).trans (Writes.ripFlags _ _ _)).mono (by simp) (by simp)))
    (by simp) (by
      simp only [MachState.setReg, ite_true, Option.some.injEq]
      exact shiftI_value sop op hop _ _ _)
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact moveTo_plain _ (by decide) (by simp) i hi
  · simp [Instr.plain, Instr.isStraight, Instr.keepsRsp]

/-- The spot of a location is a register exactly when the location is that register. -/
theorem spot_isReg {fn : Lin.Fn (Loc Reg)} (dst : Loc Reg) (r : Reg) :
    ((SelCtx.ofFn fn).spot dst).isReg r = true ↔ dst = .reg r := by
  cases dst <;> simp [SelCtx.spot, Spot.isReg]

/-- A register the pattern at `pc` must give back is live before the instruction, so it holds
its Lin word, and it is not the destination. -/
theorem StepAt.keptHeld {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {dst : Loc Reg}
    (defs : Backend.defsOf instr = [dst])
    (falls : Backend.successors (SelCtx.ofFn fn).live.code lin.pc (instrIndex instr) = [lin.pc + 1])
    {r : Reg} (keep : (SelCtx.ofFn fn).keeps lin.pc ((SelCtx.ofFn fn).spot dst) r = true) :
    mach.regs r = some (lin.vals (.reg r)) ∧ dst ≠ .reg r := by
  have both : (SelCtx.ofFn fn).live.regLiveAfter lin.pc r = true ∧
      ((SelCtx.ofFn fn).spot dst).isReg r = false := by simpa [SelCtx.keeps] using keep
  have notDst : dst ≠ .reg r := fun e => by
    have := (spot_isReg (fn := fn) dst r).mpr e; simp_all
  have live : ((SelCtx.ofFn fn).live.liveBefore (lin.pc + 1)).contains (locIndex (.reg r)) := by
    have code : (SelCtx.ofFn fn).live.code[lin.pc]? = some (instrIndex instr) := by
      simp [SelCtx.ofFn, liveInfo, h.get]
    have := both.1
    simp only [LiveInfo.regLiveAfter, code, LiveInfo.liveAfter, falls, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at this
    simpa [locIndex] using this
  rcases (liveAt (select_ok h.sel) h.get).after _ (by simp [falls]) _ live with isDef | before
  · rw [defs, List.mem_singleton] at isDef; exact absurd isDef.symm notDst
  · exact ⟨h.agrees.live _ before, notDst⟩

/-- Moving the count into `rcx` and shifting `r11` by it computes Lin's shift in `r11`. -/
theorem run_shiftCL {state : MachState} {x y : BitVec 64} (src : Src) (sop : ShiftOp) (op : BinOp)
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr))
    (lhsHeld : state.regs .r11 = some x) (rhsHeld : state.srcValue src = some y) :
    ∃ next, execStraight (moveTo .r11 (.reg .rcx) src ++ [.shiftCL sop .r11]) state = some next ∧
      next.regs .r11 = some (op.eval x y) ∧ Writes [.rcx, .r11] [] state next := by
  obtain ⟨m, run, countHeld, writes, -⟩ := run_moveTo_reg .r11 .rcx src rhsHeld
  have lhsHeld' : m.regs .r11 = some x := by rw [writes.regs _ (by decide)]; exact lhsHeld
  have value : (sop.eval x (y.toNat % 256 % 64) m.flags).value = op.eval x y := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact shiftOp_shl x y _
    · exact shiftOp_shr x y _
  refine ⟨{ m.setReg .r11 (sop.eval x (y.toNat % 256 % 64) m.flags).value with
    flags := (sop.eval x (y.toNat % 256 % 64) m.flags).flags, rip := m.rip }, ?_, ?_,
    writes.trans (((Writes.setReg m .r11 _).trans (Writes.ripFlags _ _ _)).mono (by simp)
      (by simp))⟩
  · rw [execStraight_append, run, Option.bind_some]
    simp [execStraight, execPlain, countHeld, lhsHeld']
  · simp only [MachState.setReg, ite_true]; rw [value]

/-- **The pattern of a shift by a register computes Lin's shift**, giving `rcx` back when it is
live after the instruction. -/
theorem bin_shiftCL {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat) {sop : ShiftOp}
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr)) {keep : Bool}
    (hkeep : keep = (SelCtx.ofFn fn).keeps lin.pc ((SelCtx.ofFn fn).spot dst) .rcx)
    (shape : pat = moveTo .r11 (.reg .r11) ((SelCtx.ofFn fn).src lhs) ++
      (if keep then [.movRR .r10 .rcx] else []) ++ moveTo .r11 (.reg .rcx) ((SelCtx.ofFn fn).src rhs) ++
      [.shiftCL sop .r11] ++ (if keep then [.movRR .rcx .r10] else []) ++
      finish ((SelCtx.ofFn fn).spot dst)) :
    BinRan fn frameAt lin.pc mach pat dst [.rcx] (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) := by
  obtain ⟨lhsUsed, rhsUsed, dstOk⟩ := h.binOperands
  have rhsOk := h.operandOk rhs rhsUsed
  have inFrame := h.agrees.inFrame
  obtain ⟨m1, run1, held1, writes1, -⟩ := run_moveTo_reg .r11 .r11 _ (h.srcValue lhs lhsUsed)
  have rhsKept : ∀ {regs : List Reg} {m : MachState}, Writes regs [] mach m →
      (∀ r ∈ regs, r = .r10 ∨ r = .r11) →
      m.srcValue ((SelCtx.ofFn fn).src rhs) = some (rhs.eval lin.vals) := by
    intro regs m writes scratch
    rw [srcValue_kept inFrame writes (fun e => by rcases scratch _ e with e | e <;> cases e) rhsOk
      (fun r e hr => by
        have := operand_not_scratch rhsOk r e
        rcases scratch r hr with rfl | rfl <;> simp_all) rfl]
    exact h.srcValue rhs rhsUsed
  have plainCode : ∀ i ∈ moveTo .r11 (.reg .r11) ((SelCtx.ofFn fn).src lhs) ++
      moveTo .r11 (.reg .rcx) ((SelCtx.ofFn fn).src rhs) ++ [.shiftCL sop .r11] ++
      [.movRR .r10 .rcx, .movRR .rcx .r10], i.plain = true := by
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with ((hi | hi) | rfl) | rfl | rfl
    · exact moveTo_plain _ (by decide) (by simp) i hi
    · exact moveTo_plain _ (by decide) (by simp) i hi
    all_goals simp [Instr.plain, Instr.isStraight, Instr.keepsRsp]
  cases keep with
  | false =>
    -- `rcx` is dead after the instruction or its destination
    simp only [Bool.false_eq_true, ite_false, List.append_nil] at shape
    obtain ⟨m3, run3, held3, writes3⟩ :=
      run_shiftCL _ sop op hop held1 (rhsKept writes1 (by simp))
    obtain ⟨next, ran, holds, writes⟩ := run_result inFrame dstOk (writes1.trans writes3)
      (by decide) .r11 held3
    refine ⟨⟨next, ?_, holds, writes.mono (by intro r hr; simp at hr ⊢; grind) (by simp), ?_⟩, ?_⟩
    · rw [shape, List.append_assoc, List.append_assoc, execStraight_append, run1, Option.bind_some,
        ← List.append_assoc, execStraight_append, run3, Option.bind_some]
      exact ran
    · intro r hr
      simp only [List.mem_singleton] at hr; subst hr
      cases dead : (SelCtx.ofFn fn).live.regLiveAfter lin.pc .rcx
      · exact .inr (.inl rfl)
      · have isDst : ((SelCtx.ofFn fn).spot dst).isReg .rcx = true := by
          simpa [SelCtx.keeps, dead] using hkeep
        exact .inl ((spot_isReg dst .rcx).mp isDst).symm
    · intro i hi
      rw [shape] at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact plainCode i (by
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi ⊢; grind)
      · exact finish_plain dstOk .r11 i hi
  | true =>
    -- `rcx` is live after and not the destination: it waits in `r10`
    simp only [ite_true] at shape
    obtain ⟨original, rcxNotDst⟩ := h.keptHeld rfl (successors_next _ _ _ trivial) hkeep.symm
    have rcxHeld : m1.regs .rcx = some (lin.vals (.reg .rcx)) := by
      rw [writes1.regs _ (by decide)]; exact original
    let m2 : MachState := { m1.setReg .r10 (lin.vals (.reg .rcx)) with rip := m1.rip }
    have writes2 : Writes [.r10] [] m1 m2 := Writes.setRegRip _ _ _ _
    obtain ⟨m3, run3, held3, writes3⟩ := run_shiftCL _ sop op hop
      (by rw [writes2.regs _ (by decide)]; exact held1)
      (rhsKept (writes1.trans writes2) (by simp))
    have saved : m3.regs .r10 = some (lin.vals (.reg .rcx)) := by
      rw [writes3.regs _ (by decide)]; simp [m2, MachState.setReg]
    let m4 : MachState := { m3.setReg .rcx (lin.vals (.reg .rcx)) with rip := m3.rip }
    have held4 : m4.regs .r11 = some (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) := by
      simp [m4, MachState.setReg, held3]
    have writes4 := ((writes1.trans writes2).trans writes3).trans
      (Writes.setRegRip m3 .rcx (lin.vals (.reg .rcx)) m3.rip)
    obtain ⟨next, ran, holds, writes5, -⟩ :=
      run_storeLoc (inFrame.writes writes4 (by decide)) dstOk .r11 .r11 held4
    have notWritten : Reg.rcx ∉ locRegs dst := fun hr =>
      rcxNotDst (by cases dst <;> simp_all [locRegs])
    have runSave : execStraight (moveTo .r11 (.reg .r11) ((SelCtx.ofFn fn).src lhs) ++
        [.movRR .r10 .rcx]) mach = some m2 := by
      rw [execStraight_append, run1, Option.bind_some]
      simp [execStraight, execPlain, rcxHeld, m2]
    have runBack : execStraight [.movRR .rcx .r10] m3 = some m4 := by
      simp [execStraight, execPlain, saved, m4]
    refine ⟨⟨next, ?_, holds, (writes4.trans writes5).mono (by intro r hr; simp at hr ⊢; grind)
      (by simp), ?_⟩, ?_⟩
    · rw [show pat = (moveTo .r11 (.reg .r11) ((SelCtx.ofFn fn).src lhs) ++ [.movRR .r10 .rcx]) ++
          ((moveTo .r11 (.reg .rcx) ((SelCtx.ofFn fn).src rhs) ++ [.shiftCL sop .r11]) ++
            ([.movRR .rcx .r10] ++ finish ((SelCtx.ofFn fn).spot dst))) by rw [shape]; simp,
        execStraight_append, runSave, Option.bind_some, execStraight_append, run3, Option.bind_some,
        execStraight_append, runBack, Option.bind_some]
      exact ran
    · intro r hr
      simp only [List.mem_singleton] at hr; subst hr
      right; right
      rw [writes5.regs _ notWritten, original]
      simp [MachState.setReg]
    · intro i hi
      rw [shape] at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact plainCode i (by
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi ⊢; grind)
      · exact finish_plain dstOk .r11 i hi

/-- A pattern that writes its destination writes as `PatternWrites` says with more registers,
each neither `rsp` nor callee-saved and each the destination, dead after the instruction or given
back. -/
theorem PatternWrites.withRegs {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {pc : Nat}
    {instr : Lin.Instr (Loc Reg)} {regs : List Reg} {words : List Nat} {mach mach' : MachState}
    (pw : PatternWrites fn frameAt pc instr regs words mach mach') (extra : List Reg)
    (extraOk : ∀ r ∈ extra, r ≠ .rsp ∧ r ∉ calleeSaved ∧ (Loc.reg r ∈ Backend.defsOf instr ∨
      (SelCtx.ofFn fn).live.regLiveAfter pc r = false ∨ mach'.regs r = mach.regs r)) :
    PatternWrites fn frameAt pc instr (extra ++ regs) words mach mach' where
  noRsp h := by
    rcases List.mem_append.mp h with h | h
    · exact (extraOk _ h).1 rfl
    · exact pw.noRsp h
  regOk r h := by
    rcases List.mem_append.mp h with h | h
    · rcases (extraOk r h).2.2 with e | e | e
      · exact .inl e
      · exact .inr (.inr (.inl e))
      · exact .inr (.inr (.inr e))
    · exact pw.regOk r h
  callee r h callee := by
    rcases List.mem_append.mp h with h | h
    · exact absurd callee (extraOk r h).2.1
    · exact pw.callee r h callee
  wordOk := pw.wordOk

/-- A pattern that writes its destination writes as `PatternWrites` says with more words, each
private to the frame and below every spill slot. -/
theorem PatternWrites.withWords {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {pc : Nat}
    {instr : Lin.Instr (Loc Reg)} {regs : List Reg} {words : List Nat} {mach mach' : MachState}
    (pw : PatternWrites fn frameAt pc instr regs words mach mach') (extra : List Nat)
    (extraOk : ∀ w ∈ extra, frameAt.Private (SelCtx.ofFn fn).frame w ∧
      ∀ n, w + 8 ≤ frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n) :
    PatternWrites fn frameAt pc instr regs (extra ++ words) mach mach' where
  noRsp := pw.noRsp
  regOk := pw.regOk
  callee := pw.callee
  wordOk w h := by
    rcases List.mem_append.mp h with h | h
    · exact ⟨(extraOk w h).1, fun n _ _ => .inr ((extraOk w h).2 n)⟩
    · exact pw.wordOk w h

/-- **A binary operation that falls through simulates Lin's step** once its pattern computes
Lin's word into the destination. -/
theorem step_binRan {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr} {extra : List Reg} {value : BitVec 64}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat)
    (ran : BinRan fn frameAt lin.pc mach pat dst extra value)
    (extraOk : ∀ r ∈ extra, r ≠ .rsp ∧ r ∉ calleeSaved) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst value } mach' := by
  obtain ⟨⟨next, run, holds, writes, kept⟩, plain⟩ := ran
  have mem : dst ∈ Backend.defsOf (Lin.Instr.bin dst op lhs rhs) := by simp [Backend.defsOf]
  refine step_def h (by simp [Backend.defsOf]) (successors_next _ _ _ trivial) plain run
    (writes.mono (regs' := extra ++ ([.r10, .r11] ++ locRegs dst))
      (fun r hr => by simpa [List.append_assoc] using hr) (fun w hw => hw))
    ((h.writesDst mem).withRegs extra fun r hr => ⟨(extraOk r hr).1, (extraOk r hr).2, ?_⟩) holds
  · rcases kept r hr with e | e | e
    · exact .inl (by simp [Backend.defsOf, e])
    · exact .inr (.inl e)
    · exact .inr (.inr e)

/-! ## Division -/

/-- A function that divides has its save slots. -/
theorem StepAt.saveSlots {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat)
    (needs : needsSaveSlots instr = true) :
    (SelCtx.ofFn fn).frame.saveSlots = saveOrder.length := by
  have : fn.code.any needsSaveSlots = true :=
    List.any_eq_true.mpr ⟨_, List.mem_of_getElem? h.get, needs⟩
  simp [SelCtx.ofFn, Frame.ofFn, this]

/-- The address of the save slot of a register. -/
def saveAddr (fn : Lin.Fn (Loc Reg)) (frameAt : FrameAt) (r : Reg) : Nat :=
  frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.saveOffset (saveOrder.idxOf r)

/-- The save slot of a register of `saveOrder` is private to the frame and below every spill
slot. -/
theorem save_private {fn : Lin.Fn (Loc Reg)} (frameAt : FrameAt)
    (slots : (SelCtx.ofFn fn).frame.saveSlots = saveOrder.length) {r : Reg} (hr : r ∈ saveOrder) :
    frameAt.Private (SelCtx.ofFn fn).frame (saveAddr fn frameAt r) ∧
      (∀ n, saveAddr fn frameAt r + 8 ≤ frameAt.rsp.toNat + (SelCtx.ofFn fn).frame.spillOffset n) ∧
      (SelCtx.ofFn fn).saveMem r =
        { base := .rsp, disp := ((SelCtx.ofFn fn).frame.saveOffset (saveOrder.idxOf r) : Int) } := by
  have := (Frame.dataOffset_le_stackBytes (SelCtx.ofFn fn).frame)
  have idx : saveOrder.idxOf r < saveOrder.length := List.idxOf_lt_length_of_mem hr
  refine ⟨⟨by simp [saveAddr], ?_⟩, fun n => ?_, rfl⟩ <;>
    simp only [saveAddr, Frame.saveOffset, Frame.spillOffset, Frame.dataOffset, roundUp16,
      slots, saveOrder, List.length_cons, List.length_nil] at * <;> omega

/-- The save slots of two registers of `saveOrder` do not overlap. -/
theorem saveAddr_apart {fn : Lin.Fn (Loc Reg)} (frameAt : FrameAt) {r r' : Reg}
    (hr : r ∈ saveOrder) (hr' : r' ∈ saveOrder) (ne : r ≠ r') :
    saveAddr fn frameAt r + 8 ≤ saveAddr fn frameAt r' ∨
      saveAddr fn frameAt r' + 8 ≤ saveAddr fn frameAt r := by
  have idxNe : saveOrder.idxOf r ≠ saveOrder.idxOf r' := by
    simp only [saveOrder, List.mem_cons, List.not_mem_nil, or_false] at hr hr'
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl ne | decide
  simp only [saveAddr, Frame.saveOffset]
  omega

/-- **Storing kept registers to their save slots** leaves each register's word in its slot and
writes nothing but the slots. -/
theorem run_saves {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt}
    (slots : (SelCtx.ofFn fn).frame.saveSlots = saveOrder.length) :
    ∀ (kept : List Reg) (state : MachState), (∀ r ∈ kept, r ∈ saveOrder) → kept.Nodup →
      InFrame (SelCtx.ofFn fn) frameAt state → (∀ r ∈ kept, (state.regs r).isSome) →
      ∃ next, execStraight (kept.map fun r => .store64 ((SelCtx.ofFn fn).saveMem r) r) state =
          some next ∧ Writes [] (kept.map (saveAddr fn frameAt)) state next ∧
        ∀ r ∈ kept, next.load 8 ((SelCtx.ofFn fn).saveMem r) = state.regs r
  | [], state, _, _, _, _ => ⟨state, rfl, (Writes.refl _).mono (by simp) (by simp), by simp⟩
  | r :: rest, state, inSave, distinct, inFrame, defined => by
    obtain ⟨priv, -, mem⟩ := save_private frameAt slots (inSave r (by simp))
    obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (defined r (by simp))
    have fits : (SelCtx.ofFn fn).frame.saveOffset (saveOrder.idxOf r) + 8 ≤
        (SelCtx.ofFn fn).frame.stackBytes := by
      have := (Frame.dataOffset_le_stackBytes (SelCtx.ofFn fn).frame)
      unfold FrameAt.Private saveAddr at priv; omega
    obtain ⟨addr, writable⟩ := inFrame.word fits
    let first : MachState := { state.stored 8 (saveAddr fn frameAt r) value with rip := state.rip }
    have writes1 : Writes [] [saveAddr fn frameAt r] state first :=
      ((Writes.stored _ _ _).trans (Writes.rip _ _)).mono (by simp) (by simp)
    obtain ⟨next, run, writes, loads⟩ := run_saves slots rest first
      (fun r' h => inSave r' (by simp [h])) (List.nodup_cons.mp distinct).2
      (inFrame.writes writes1 (by simp)) (fun r' h => by
        rw [writes1.regs r' (by simp)]; exact defined r' (by simp [h]))
    refine ⟨next, ?_, (writes1.trans writes).mono (by simp) (by simp), fun r' h => ?_⟩
    · simp only [List.map_cons, execStraight]
      rw [show execPlain state state.rip (.store64 ((SelCtx.ofFn fn).saveMem r) r) = some first by
        simp [execPlain, held, MachState.store, mem, addr, MachState.storeAt_some value writable,
          first, saveAddr], Option.bind_some]
      exact run
    · rcases List.mem_cons.mp h with rfl | h
      · -- the later stores miss this slot
        obtain ⟨-, -, mem'⟩ := save_private frameAt slots (inSave r' (by simp))
        rw [mem', writes.load_apart (by simp) (inFrame.writes writes1 (by simp)).defined
          (inFrame.writes writes1 (by simp)).rsp (by have := inFrame.noWrap; omega) (fun w hw => by
            simp only [List.mem_map] at hw
            obtain ⟨r'', h'', rfl⟩ := hw
            have ne : r' ≠ r'' := fun e => (List.nodup_cons.mp distinct).1 (e ▸ h'')
            have := saveAddr_apart (fn := fn) frameAt (inSave r' (by simp)) (inSave r'' (by simp [h'']))
              ne
            unfold saveAddr at this ⊢; omega)]
        simp only [MachState.load, Option.bind_eq_bind]
        rw [show first.addr _ = some (saveAddr fn frameAt r') from addr, Option.bind_some,
          show first.loadAt = (state.stored 8 (saveAddr fn frameAt r') value).loadAt from rfl,
          MachState.loadAt_stored_same8 state value (by unfold saveAddr; exact writable)]
        simp [held]
      · rw [loads r' h, writes1.regs r' (by simp)]

/-- **Loading kept registers back from their save slots** gives each its slot's word and writes
nothing but those registers. -/
theorem run_restores {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} (value : Reg → BitVec 64) :
    ∀ (kept : List Reg) (state : MachState), (∀ r ∈ kept, r ≠ .rsp) → kept.Nodup →
      (∀ r ∈ kept, state.load 8 ((SelCtx.ofFn fn).saveMem r) = some (value r)) →
      ∃ next, execStraight (kept.map fun r => .load64 r ((SelCtx.ofFn fn).saveMem r)) state =
          some next ∧ Writes kept [] state next ∧ ∀ r ∈ kept, next.regs r = some (value r)
  | [], state, _, _, _ => ⟨state, rfl, Writes.refl _, by simp⟩
  | r :: rest, state, notRsp, distinct, loads => by
    let first : MachState := { state.setReg r (value r) with rip := state.rip }
    have writes1 : Writes [r] [] state first := Writes.setRegRip _ _ _ _
    obtain ⟨next, run, writes, held⟩ := run_restores (fn := fn) (frameAt := frameAt) value rest first
      (fun r' h => notRsp r' (by simp [h])) (List.nodup_cons.mp distinct).2 (fun r' h => by
        rw [← loads r' (by simp [h])]
        simp only [MachState.load, MachState.addr, SelCtx.saveMem, Frame.saveMem,
          Option.bind_eq_bind]
        rw [writes1.regs .rsp (by simpa using (notRsp r (by simp)).symm)]
        rw [show MachState.loadAt first = MachState.loadAt state from rfl])
    refine ⟨next, ?_, (writes1.trans writes).mono (by simp) (by simp), fun r' h => ?_⟩
    · simp only [List.map_cons, execStraight]
      rw [show execPlain state state.rip (.load64 r ((SelCtx.ofFn fn).saveMem r)) = some first by
        simp [execPlain, loads r (by simp), first], Option.bind_some]
      exact run
    · rcases List.mem_cons.mp h with rfl | h
      · rw [writes.regs _ (List.nodup_cons.mp distinct).1]; simp [first, MachState.setReg]
      · exact held r' h

/-- The bound on `rsp` of a state whose `rsp` is the body's. -/
theorem StepAt.boundOf {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {state : MachState}
    (rsp : state.regs .rsp = some frameAt.rsp) :
    ∃ r, state.regs .rsp = some r ∧ frameAt.low ≤ r.toNat ∧ r.toNat ≤ frameAt.top :=
  ⟨frameAt.rsp, rsp, h.agrees.stackWritable.1, by have := h.agrees.frameTop; omega⟩

/-- A plain piece in the middle of a pattern runs in `stepCode` from its index to the index
after it. -/
theorem StepAt.runPiece {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {pre piece post : List Instr}
    (split : pat = pre ++ piece ++ post) (plain : ∀ i ∈ piece, i.plain = true)
    {state next : MachState} (rsp : state.regs .rsp = some frameAt.rsp)
    (ran : execStraight piece state = some next) :
    CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc + pre.length) state
      (patternStart fn lin.pc + pre.length + piece.length) next :=
  codeSteps_keepsRsp instrs (fun i hi => by have := plain i hi; simp_all [Instr.plain])
    (fun i hi => by have := plain i hi; simp_all [Instr.plain])
    (fun i hi => by
      have := h.at_ (pre.length + i) (by rw [split]; simp; omega)
      simp only [split, List.append_assoc] at this
      rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)] at this
      simpa [Nat.add_assoc] using this)
    (h.boundOf rsp) ran

/-- The instruction just after a prefix of a pattern. -/
theorem StepAt.atSplit {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {instr : Lin.Instr (Loc Reg)}
    {pat : List Instr} (h : StepAt fn instrs frameAt lin mach instr pat) {pre post : List Instr}
    {i : Instr} (split : pat = pre ++ i :: post) :
    instrs[patternStart fn lin.pc + pre.length]? = some i := by
  have := h.at_ pre.length (by rw [split]; simp)
  simpa [split] using this

/-- **The pattern of a division simulates Lin's step.** It keeps `rax` and `rdx` in their save
slots when they are live after it, jumps over the division when the divisor is zero, which
leaves the divisor, zero, as Lin's result, and otherwise divides. -/
theorem step_div {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat)
    (hop : op = .udiv ∨ op = .urem) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1,
                   vals := Lin.setVal lin.vals dst (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) }
        mach' := by
  obtain ⟨lhsUsed, rhsUsed, dstOk⟩ := h.binOperands
  have lhsOk := h.operandOk lhs lhsUsed
  have slots := h.saveSlots (by rcases hop with rfl | rfl <;> rfl)
  have inFrame := h.agrees.inFrame
  let ctx := SelCtx.ofFn fn
  let kept : List Reg := [Reg.rax, .rdx].filter (ctx.keeps lin.pc (ctx.spot dst))
  let remainder : Bool := op == .urem
  let label : Nat := ctx.freshBase + lin.pc
  let res : Reg := if remainder then .rdx else .rax
  let pre : List Instr := moveTo .r11 (.reg .r11) (ctx.src rhs) ++
    kept.map (fun r => .store64 (ctx.saveMem r) r) ++ moveTo .r11 (.reg .rax) (ctx.src lhs)
  let tail : List Instr := kept.map (fun r => .load64 r (ctx.saveMem r)) ++ finish (ctx.spot dst)
  have shape : pat = pre ++ [.testRR .r11 .r11, .jcc .e label, .div .r11, .movRR .r11 res,
      .label label] ++ tail := by
    have := h.selected
    rcases hop with rfl | rfl <;> simp [selectInstr, selectBin, selectDiv] at this <;>
      rw [← this] <;> simp [pre, tail, kept, res, remainder, label, ctx]
  have inKept : ∀ r ∈ kept, (r = .rax ∨ r = .rdx) ∧ mach.regs r = some (lin.vals (.reg r)) ∧
      dst ≠ .reg r := fun r hr => by
    simp only [kept, List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false] at hr
    exact ⟨hr.1, h.keptHeld rfl (successors_next _ _ _ trivial) hr.2⟩
  have keptNodup : kept.Nodup := (List.filter_sublist).nodup (by decide)
  have keptRegs : ∀ r ∈ kept, r ≠ .rsp ∧ r ≠ .r11 ∧ r ≠ .r10 := fun r hr => by
    rcases (inKept r hr).1 with rfl | rfl <;> decide
  -- the divisor into `r11`, the kept registers to their slots, the dividend into `rax`
  obtain ⟨m1, run1, held1, writes1, -⟩ :=
    run_moveTo_reg .r11 .r11 (ctx.src rhs) (h.srcValue rhs rhsUsed)
  have inOrder : ∀ r ∈ kept, r ∈ saveOrder := fun r hr => by
    rcases (inKept r hr).1 with rfl | rfl <;> decide
  obtain ⟨m2, run2, writes2, saved2⟩ := run_saves slots kept m1 inOrder
    keptNodup (inFrame.writes writes1 (by decide)) (fun r hr => by
      rw [writes1.regs r (by simp [(keptRegs r hr).2.1])]; simp [(inKept r hr).2.1])
  have lhsHeld : m2.srcValue (ctx.src lhs) = some (lhs.eval lin.vals) := by
    rw [← h.srcValue lhs lhsUsed]
    cases lhs with
    | imm _ => rfl
    | loc loc =>
      exact spotValue_kept inFrame (writes1.trans writes2) (by decide) (lhsOk _ rfl)
        (fun r e => by subst e; have := locOk_reg (lhsOk _ rfl); simp [this.2.2.2])
        (fun n _ w hw => by
          simp only [List.nil_append, List.mem_map] at hw
          obtain ⟨r, hr, rfl⟩ := hw
          exact .inr ((save_private frameAt slots (inOrder r hr)).2.1 n))
  obtain ⟨m3, run3, held3, writes3, -⟩ := run_moveTo_reg .r11 .rax (ctx.src lhs) lhsHeld
  have divisor : m3.regs .r11 = some (rhs.eval lin.vals) := by
    rw [writes3.regs _ (by decide), writes2.regs _ (by simp)]; exact held1
  have writes123 : Writes [.r11, .rax] (kept.map (saveAddr fn frameAt)) mach m3 :=
    ((writes1.trans writes2).trans writes3).mono (by simp) (by simp)
  have saved3 : ∀ r ∈ kept, m3.load 8 (ctx.saveMem r) = some (lin.vals (.reg r)) := fun r hr => by
    obtain ⟨-, -, mem⟩ := save_private frameAt slots (inOrder r hr)
    rw [mem, writes3.load_apart (by simp) (inFrame.writes (writes1.trans writes2) (by decide)).defined
      (inFrame.writes (writes1.trans writes2) (by decide)).rsp (by
        have := (save_private frameAt slots (inOrder r hr)).1
        have := inFrame.noWrap; have := Frame.dataOffset_le_stackBytes (SelCtx.ofFn fn).frame
        unfold FrameAt.Private saveAddr at *; omega) (by simp), ← mem, saved2 r hr,
      writes1.regs r (by simp [(keptRegs r hr).2.1]), (inKept r hr).2.1]
  let testFlags : Flags := resultFlags (rhs.eval lin.vals) false false
  let m4 : MachState := { m3 with flags := testFlags, rip := m3.rip }
  have rsp4 : m4.regs .rsp = some frameAt.rsp := (writes123.regs .rsp (by simp)).trans h.agrees.rsp
  have first : CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
      (patternStart fn lin.pc + (pre.length + 1)) m4 := by
    have := h.runPiece (pre := []) (piece := pre ++ [.testRR .r11 .r11])
      (post := [.jcc .e label, .div .r11, .movRR .r11 res, .label label] ++ tail) (next := m4)
      (by rw [shape]; simp) (fun i hi => by
        simp only [List.mem_append, List.mem_singleton, pre, List.mem_map] at hi
        rcases hi with ((hi | ⟨r, -, rfl⟩) | hi) | rfl
        · exact moveTo_plain _ (by decide) (by simp) i hi
        · simp [Instr.plain, Instr.isStraight, Instr.keepsRsp]
        · exact moveTo_plain _ (by decide) (by simp) i hi
        · simp [Instr.plain, Instr.isStraight, Instr.keepsRsp])
      h.agrees.rsp (by
        rw [execStraight_append, show pre = (moveTo .r11 (.reg .r11) (ctx.src rhs) ++
          kept.map (fun r => .store64 (ctx.saveMem r) r)) ++ moveTo .r11 (.reg .rax) (ctx.src lhs)
          from rfl, execStraight_append, execStraight_append, run1, Option.bind_some, run2,
          Option.bind_some, run3, Option.bind_some]
        simp [execStraight, execPlain, divisor, m4, testFlags])
    simpa using this
  -- the rest of the pattern, from the label on, in either branch
  have rest : ∀ t : MachState, ∀ regs : List Reg, (∀ r ∈ regs, r = .r11 ∨ r = .rax ∨ r = .rdx) →
      Writes regs (kept.map (saveAddr fn frameAt)) mach t →
      t.regs .r11 = some (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) →
      (∀ r ∈ kept, t.load 8 (ctx.saveMem r) = some (lin.vals (.reg r))) →
      ∃ next, CodeStepsIn instrs frameAt.low frameAt.top
          (patternStart fn lin.pc + (pre.length + 5)) t (patternStart fn (lin.pc + 1)) next ∧
        Agrees (SelCtx.ofFn fn) frameAt
          { lin with pc := lin.pc + 1,
                     vals := Lin.setVal lin.vals dst (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) }
          next := by
    intro t regs inRegs writesT resultT savedT
    have noRsp : Reg.rsp ∉ regs := fun e => by rcases inRegs _ e with e | e | e <;> cases e
    obtain ⟨t2, run4, writes4, restored⟩ := run_restores (fn := fn) (frameAt := frameAt)
      (fun r => lin.vals (.reg r)) kept t (fun r hr => (keptRegs r hr).1) keptNodup savedT
    have result2 : t2.regs .r11 = some (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) := by
      rw [writes4.regs _ (fun e => (keptRegs _ e).2.1 rfl)]; exact resultT
    have writesT2 := writesT.trans writes4
    obtain ⟨next, run5, holds, writes5, -⟩ := run_storeLoc (inFrame.writes writesT2 (by
      simp only [List.mem_append, not_or]; exact ⟨noRsp, fun e => (keptRegs _ e).1 rfl⟩))
      dstOk .r11 .r11 result2
    have rspT : t.regs .rsp = some frameAt.rsp := (writesT.regs .rsp noRsp).trans h.agrees.rsp
    refine ⟨next, ?_, ?_⟩
    · have := h.runPiece (pre := pre ++ [.testRR .r11 .r11, .jcc .e label, .div .r11,
          .movRR .r11 res, .label label]) (piece := tail) (post := []) (by rw [shape]; simp)
        (fun i hi => by
          simp only [List.mem_append, tail, List.mem_map] at hi
          rcases hi with ⟨r, hr, rfl⟩ | hi
          · simp [Instr.plain, Instr.isStraight, Instr.keepsRsp, (keptRegs r hr).1]
          · exact finish_plain dstOk .r11 i hi)
        rspT (by rw [execStraight_append, run4, Option.bind_some]; exact run5)
      have next := h.next
      rw [shape] at next
      simp only [List.length_append, List.length_cons, List.length_nil] at this next
      rw [next]; simpa [Nat.add_assoc] using this
    · have mem : dst ∈ Backend.defsOf (Lin.Instr.bin dst op lhs rhs) := by simp [Backend.defsOf]
      refine agrees_step h.sel h.agrees h.get (by simp [successors_next _ _ (.bin dst op lhs rhs)
          trivial]) rfl rfl ((writesT2.trans writes5).mono
          (regs' := [.rax, .rdx] ++ ([.r10, .r11] ++ locRegs dst)) (fun r hr => by
            simp only [List.mem_append] at hr
            rcases hr with (hr | hr) | hr
            · rcases inRegs r hr with rfl | rfl | rfl <;> simp
            · rcases (inKept r hr).1 with rfl | rfl <;> simp
            · simp [hr]) (fun w hw => by simpa using hw))
        (((h.writesDst mem).withRegs [.rax, .rdx] fun r hr => ⟨by
            simp at hr; rcases hr with rfl | rfl <;> decide, by
            simp at hr; rcases hr with rfl | rfl <;> decide, ?_⟩).withWords
            (kept.map (saveAddr fn frameAt)) fun w hw => by
          simp only [List.mem_map] at hw
          obtain ⟨r, hr, rfl⟩ := hw
          exact ⟨(save_private frameAt slots (inOrder r hr)).1,
            (save_private frameAt slots (inOrder r hr)).2.1⟩) ?_ ?_
      · -- `rax` and `rdx` are given back when kept, and otherwise dead or the destination
        by_cases keep : ctx.keeps lin.pc (ctx.spot dst) r = true
        · have hk : r ∈ kept := by simp [kept, keep]; simpa using hr
          right; right
          rw [writes5.regs r (fun e => (inKept r hk).2.2 (by
            cases dst <;> simp_all [locRegs])), restored r hk, (inKept r hk).2.1]
        · cases dead : (SelCtx.ofFn fn).live.regLiveAfter lin.pc r
          · exact .inr (.inl rfl)
          · have isDst : (ctx.spot dst).isReg r = true := by
              simpa [ctx, SelCtx.keeps, dead] using keep
            exact .inl (by simp [Backend.defsOf, ((spot_isReg dst r).mp isDst).symm])
      · intro loc hloc
        simp only [Backend.defsOf, List.mem_singleton] at hloc; subst hloc
        simpa [Lin.setVal] using holds
      · intro loc hloc
        simp only [Backend.defsOf, List.mem_singleton] at hloc
        simp [Lin.setVal, hloc]
  -- the test of the divisor, then the conditional jump over the division
  have atJcc : instrs[patternStart fn lin.pc + (pre.length + 1)]? = some (.jcc .e label) := by
    have := h.atSplit (pre := pre ++ [.testRR .r11 .r11]) (i := .jcc .e label)
      (post := [.div .r11, .movRR .r11 res, .label label] ++ tail) (by rw [shape]; simp)
    rwa [show (pre ++ [Instr.testRR .r11 .r11]).length = pre.length + 1 by simp] at this
  have atLabel : instrs[patternStart fn lin.pc + (pre.length + 4)]? = some (.label label) := by
    have := h.atSplit (pre := pre ++ [.testRR .r11 .r11, .jcc .e label, .div .r11,
      .movRR .r11 res]) (i := .label label) (post := tail) (by rw [shape]; simp)
    rwa [show (pre ++ [Instr.testRR .r11 .r11, .jcc .e label, .div .r11, .movRR .r11 res]).length =
      pre.length + 4 by simp] at this
  have labelStep : ∀ t : MachState, stepCode instrs (patternStart fn lin.pc + (pre.length + 4)) t =
      some { pc := patternStart fn lin.pc + (pre.length + 5), state := t } := fun t => by
    simp [stepCode, atLabel]; omega
  have saved4 : ∀ r ∈ kept, m4.load 8 (ctx.saveMem r) = some (lin.vals (.reg r)) := saved3
  have writes4 : Writes [.r11, .rax] (kept.map (saveAddr fn frameAt)) mach m4 :=
    (writes123.trans (Writes.ripFlags m3 m3.rip testFlags)).mono (by simp) (by simp)
  by_cases zero : rhs.eval lin.vals = 0
  · -- the jump over the division leaves the divisor, zero, which is Lin's result
    have noLabel : ∀ i ∈ pre, (i == Instr.label label) = false := by
      intro i hi
      simp only [pre, List.mem_append, List.mem_map] at hi
      rcases hi with (hi | ⟨r, -, rfl⟩) | hi
      · exact beq_false_of_ne fun e => moveTo_noLabel _ _ _ label (e ▸ hi)
      · rfl
      · exact beq_false_of_ne fun e => moveTo_noLabel _ _ _ label (e ▸ hi)
    have labelAt : labelIndex instrs label = some (patternStart fn lin.pc + (pre.length + 4)) :=
      labelIndex_at h.sel h.get h.selected (by
        rw [shape, List.append_assoc, List.findIdx?_append, List.findIdx?_eq_none_iff.mpr noLabel]
        simp [List.findIdx?_cons]; omega)
        (fun p _ e => by
          have := label_lt_freshBase e (l := label) (by simp [instrLabels])
          simp only [label, ctx] at this; omega)
        (fun p lt e => by simp only [label, ctx] at e; omega)
    obtain ⟨next, run, agrees'⟩ := rest m4 [.r11, .rax] (by simp) writes4
      (by rw [show m4.regs = m3.regs from rfl, divisor, zero]
          rcases hop with rfl | rfl <;> simp [BinOp.eval]) saved4
    refine ⟨next, first.trans (.step _ _ ⟨patternStart fn lin.pc + (pre.length + 4), m4⟩ _ _
      (h.boundOf rsp4) ?_ (.step _ _ ⟨patternStart fn lin.pc + (pre.length + 5), m4⟩ _ _
        (h.boundOf rsp4) (labelStep m4) run)), agrees'⟩
    simp [stepCode, atJcc, m4, testFlags, Cond.eval, resultFlags, zero, labelAt]
  · -- the division computes Lin's quotient or remainder
    have zero' : ¬ (rhs.eval lin.vals = 0#64) := zero
    let x := lhs.eval lin.vals
    let y := rhs.eval lin.vals
    let m5 : MachState := { (m4.setReg .rax (x / y)).setReg .rdx (x % y) with
      flags := Flags.undefined, rip := m4.rip }
    let value : BitVec 64 := if remainder then x % y else x / y
    let m6 : MachState := { m5.setReg .r11 value with rip := m5.rip }
    have writes56 : Writes [.rax, .rdx, .r11] [] m4 m6 :=
      ((((Writes.setReg m4 .rax _).trans (Writes.setReg _ .rdx _)).trans
        (Writes.ripFlags _ _ _)).trans (Writes.setRegRip m5 .r11 value m5.rip)).mono
        (by simp) (by simp)
    have rsp6 : m6.regs .rsp = some frameAt.rsp := (writes56.regs .rsp (by simp)).trans rsp4
    have divide := h.runPiece (pre := pre ++ [.testRR .r11 .r11, .jcc .e label])
      (piece := [.div .r11, .movRR .r11 res]) (post := .label label :: tail) (next := m6)
      (by rw [shape]; simp)
      (by intro i hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
          rcases hi with rfl | rfl <;> simp [Instr.plain, Instr.isStraight, Instr.keepsRsp])
      rsp4 (by
          have rax4 : m4.regs .rax = some x := held3
          have r11 : m4.regs .r11 = some y := divisor
          rcases hop with rfl | rfl <;>
            simp [execStraight, execPlain, rax4, r11, zero', m5, m6, res, value, y, remainder,
              MachState.setReg])
    obtain ⟨next, run, agrees'⟩ := rest m6 [.r11, .rax, .rax, .rdx, .r11] (by simp)
      ((writes4.trans writes56).mono (by simp) (by simp))
      (by
        simp only [m6, MachState.setReg, ite_true, value, remainder]
        rcases hop with rfl | rfl <;> simp [BinOp.eval, x, y] <;> intro e <;> exact absurd e zero)
      (fun r hr => by
        obtain ⟨-, -, mem⟩ := save_private frameAt slots (inOrder r hr)
        rw [mem, writes56.load_apart (by simp) (inFrame.writes writes4 (by simp)).defined rsp4
          (by
            have := (save_private frameAt slots (inOrder r hr)).1
            have := inFrame.noWrap; have := Frame.dataOffset_le_stackBytes (SelCtx.ofFn fn).frame
            unfold FrameAt.Private saveAddr at *; omega) (by simp), ← mem]
        exact saved4 r hr)
    refine ⟨next, first.trans (.step _ _ ⟨patternStart fn lin.pc + (pre.length + 1) + 1, m4⟩ _ _
      (h.boundOf rsp4) ?_ ?_), agrees'⟩
    · simp [stepCode, atJcc, m4, testFlags, Cond.eval, resultFlags, zero']
    · have := divide.trans (.step _ _ ⟨patternStart fn lin.pc + (pre.length + 5), m6⟩ _ _
        (h.boundOf rsp6) (by simpa [Nat.add_assoc] using labelStep m6) run)
      simpa [Nat.add_assoc] using this

/-- **The pattern of a shift simulates Lin's step.** -/
theorem step_shift {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat) {sop : ShiftOp}
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr))
    (selected : selectShift ((SelCtx.ofFn fn).keeps lin.pc ((SelCtx.ofFn fn).spot dst) .rcx) sop
      ((SelCtx.ofFn fn).spot dst) ((SelCtx.ofFn fn).src lhs) ((SelCtx.ofFn fn).src rhs) = pat) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1,
                   vals := Lin.setVal lin.vals dst (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) }
        mach' := by
  cases rhs with
  | imm count =>
    exact step_binRan h (bin_shiftI h hop (by simpa [selectShift, SelCtx.src] using selected.symm))
      (by simp)
  | loc loc =>
    exact step_binRan h (bin_shiftCL h hop rfl (by simpa [selectShift, SelCtx.src] using selected.symm))
      (by simp [calleeSaved])

/-- **The pattern of a binary operation simulates Lin's step.** -/
theorem step_bin {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} {dst : Loc Reg} {op : BinOp}
    {lhs rhs : Lin.Operand (Loc Reg)} {pat : List Instr}
    (h : StepAt fn instrs frameAt lin mach (.bin dst op lhs rhs) pat) :
    ∃ mach', CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
        (patternStart fn (lin.pc + 1)) mach' ∧
      Agrees (SelCtx.ofFn fn) frameAt
        { lin with pc := lin.pc + 1,
                   vals := Lin.setVal lin.vals dst (op.eval (lhs.eval lin.vals) (rhs.eval lin.vals)) }
        mach' := by
  have selected := h.selected
  simp only [selectInstr, selectBin, Except.ok.injEq] at selected
  cases op
  case udiv | urem => exact step_div h (by simp)
  case add | sub | band | bor | bxor => exact step_binRan h (bin_alu h rfl selected.symm) (by simp)
  case mul => exact step_binRan h (bin_mul h selected.symm) (by simp)
  case eq | ne | ult | ule => exact step_binRan h (bin_setcc h rfl selected.symm) (by simp)
  case shl => exact step_shift h (sop := .shl) (by simp) selected
  case shr => exact step_shift h (sop := .shr) (by simp) selected

/-- **A pattern that neither calls nor returns simulates Lin's step.** From a machine state that
agrees with a Lin state at the start of the pattern of Lin's next instruction, `stepCode` runs
the selected instructions to the start of the pattern of the instruction after Lin's step, in a
state that agrees with Lin's state there. -/
theorem selectStep :
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (frameAt : FrameAt) (env : MachEnv)
    (calls : CallEnv 64) (junk : Nat → Loc Reg → Word 64) (lin lin' : Lin.State (Loc Reg) 64)
    (mach : MachState),
    select fn = .ok instrs →
    Agrees (SelCtx.ofFn fn) frameAt lin mach →
    (fn.code[lin.pc]?).any isStraight = true →
    Lin.step (frameSetting env calls fn frameAt junk) fn.code lin = some (.running lin') →
    ∃ mach' : MachState, CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
      (patternStart fn lin'.pc) mach' ∧ Agrees (SelCtx.ofFn fn) frameAt lin' mach' := by
  intro fn instrs frameAt env calls junk lin lin' mach sel agrees straight step
  obtain ⟨instr, hget⟩ : ∃ instr, fn.code[lin.pc]? = some instr := by
    cases e : fn.code[lin.pc]? with
    | none => simp [e] at straight
    | some instr => exact ⟨instr, rfl⟩
  obtain ⟨pat, hpat, -, hat, hnext⟩ := pattern_at sel hget
  have h : StepAt fn instrs frameAt lin mach instr pat := ⟨sel, agrees, hget, hpat, hat, hnext⟩
  simp only [hget, Option.any_some] at straight
  simp only [Lin.step, hget] at step
  cases instr with
  | mov dst src =>
    simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at step
    subst step; exact step_mov h
  | bin dst op lhs rhs =>
    simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at step
    subst step; exact step_bin h
  | frameAddr dst offset =>
    simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at step
    subst step; exact step_frameAddr h
  | load dst width addr offset =>
    simp only [Option.map_eq_some_iff, Lin.State.next, Lin.Config.running.injEq] at step
    obtain ⟨value, load, rfl⟩ := step
    exact step_load h load
  | store width addr offset src =>
    simp only [Option.map_eq_some_iff, Lin.Config.running.injEq] at step
    obtain ⟨linMem, store, rfl⟩ := step
    exact step_store h store
  | call | syscall | ret => simp [isStraight] at straight
  | label l =>
    simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at step
    subst step; exact step_label h
  | tick n =>
    simp only [Option.some.injEq, Lin.Config.running.injEq] at step
    subst step; exact step_tick h
  | jmp l =>
    simp only [Lin.State.jump, Option.map_eq_some_iff, Lin.Config.running.injEq] at step
    obtain ⟨q, found, rfl⟩ := step
    exact step_jmp h found
  | jnz cond l =>
    dsimp only at step
    split at step
    · rename_i nonzero
      simp only [Lin.State.jump, Option.map_eq_some_iff, Lin.Config.running.injEq] at step
      obtain ⟨q, found, rfl⟩ := step
      exact step_jnz h (fun _ => found) (fun zero => absurd zero nonzero)
    · rename_i zero
      simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at step
      subst step
      exact step_jnz h (fun nonzero => absurd (by simpa using zero) nonzero) (fun _ => rfl)
  | jcmp cmp lhs rhs l =>
    dsimp only at step
    split at step
    · rename_i holds
      simp only [Lin.State.jump, Option.map_eq_some_iff, Lin.Config.running.injEq] at step
      obtain ⟨q, found, rfl⟩ := step
      exact step_jcmp h (fun _ => found) (fun fails => by simp_all)
    · rename_i fails
      simp only [Lin.State.next, Option.some.injEq, Lin.Config.running.injEq] at step
      subst step
      exact step_jcmp h (fun holds => by simp_all) (fun _ => rfl)

end Millipede.X64
