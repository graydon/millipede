module

public import Millipede.Target.X64.SelMem
public import Millipede.Target.X64.SelLemmas

/-!
# The patterns that neither call nor return

`selectStep` proves `SelectStep.Statement`: the pattern of a Lin instruction that neither calls
nor returns runs in `stepCode` from a state that agrees with Lin to the start of the pattern Lin
goes to next, in a state that agrees with Lin's state after its step.

Each pattern is a few loads of operands into registers, one operation, and a store of the result
to the destination's spot. The run lemmas `run_moveTo_reg`, `run_toReg`, `run_toAluSrc`,
`run_storeLoc` and `run_moveLoc` run those pieces and say what they write, as `Writes`. The
step lemma `agrees_step` turns what a pattern writes into agreement after Lin's step: the
registers it writes are the destination, the scratch registers and registers dead after the
instruction, the words it writes are the destination's spill slot and save slots, and the
destination holds Lin's new word. The per-instruction lemmas `step_mov`, `step_bin`,
`step_frameAddr`, `step_load`, `step_store` and `step_control` combine them.
-/

@[expose] public section

namespace Millipede.X64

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

/-- Setting a register and `rip` writes the register. -/
theorem writes_setRegRip (state : MachState) (r : Reg) (value rip : BitVec 64) :
    Writes [r] [] state { state.setReg r value with rip } :=
  ((Writes.setReg state r value).trans (Writes.rip _ rip)).mono (by simp) (by simp)

/-- Moving a source into a register leaves its word there and writes nothing else. -/
theorem run_moveTo_reg (scratch d : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : state.srcValue src = some value) :
    ∃ next, execStraight (moveTo scratch (.reg d) src) state = some next ∧
      next.regs d = some value ∧ Writes [d] [] state next ∧ next.flags = state.flags := by
  have setReg := fun (v : BitVec 64) => writes_setRegRip state d v state.rip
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
        writes_setRegRip state scratch _ state.rip, rfl⟩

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
  show r ∈ savedRegsOf fn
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

end Millipede.X64
