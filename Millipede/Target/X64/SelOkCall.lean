module

public import Millipede.Target.X64.SelOkPieces
public import Millipede.Backend.SelSyscall

/-!
# x86-64's calls and returns for generic selection

`ret_step`, `call_step`, and `ccall_step` prove the call and return fields of `SelTarget.Patterns`
using the shared `StepAt`/`StepAtReady` site from `SelOkPieces`, each taking one machine step at an
assembled instruction. `ccall_step` factors the post-call register and memory projections of
`ccallNextState` once in `ccallNextState_proj`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (codeAddr)
open MachState (stored loadAt_stored_same8)

/-! ## Returns and direct calls -/

/-- Outcome of stepping an assembled `ret`. This is proof-only evidence. -/
public structure RetOut (site : StepAt) (retAddr sp : BitVec 64) (next : MachState) : Prop where
  /-- one machine step reaches `next` -/
  stepped : step site.env site.state = some next
  /-- `rip` jumps to `retAddr` -/
  rip : next.rip = retAddr
  /-- `rsp` advances by 8 bytes -/
  rsp : next.regs .rsp = some (sp + BitVec.ofNat 64 8)
  /-- every register other than `rsp` is preserved -/
  regs : ∀ r, r ≠ .rsp → next.regs r = site.state.regs r
  /-- memory is unchanged -/
  mem : next.mem = site.state.mem
  /-- undefinedness marks are unchanged -/
  undef : next.undef = site.state.undef
  /-- world state is unchanged -/
  world : next.world = site.state.world
  /-- the machine remains running -/
  running : next.exitStatus = none

/-- A return pops the return address into `rip` in one step at an assembled `ret`. -/
public theorem ret_step {site : StepAt} {retAddr sp : BitVec 64} (ready : StepAtReady site .ret)
    (h : site.state.load 8 (Sel.slotMem 0) = some retAddr ∧ site.state.regs .rsp = some sp) :
    ∃ next, RetOut site retAddr sp next := by
  obtain ⟨hret, hsp⟩ := h
  have hstep :=
    step_at
      ⟨site.env, site.placement, site.instrs, site.asm, site.state, site.pc, .ret, .plain .ret⟩
      ⟨ready.placed, ready.running, ready.rip, ready.get, by simp, rfl, rfl⟩
  simp [MachState.load, MachState.addr, Sel.slotMem, hsp] at hret
  cases hload : site.state.loadAt 8 sp.toNat <;>
    simp only [hload, Option.bind_none, Option.bind_some, reduceCtorEq] at hret
  refine
    ⟨{ site.state.setReg .rsp (sp + 8) with rip := retAddr }, ?_, rfl, by simp [MachState.setReg],
      fun r hne => by simp [MachState.setReg, hne], rfl, rfl, rfl, ready.running⟩
  rw [hstep]
  simp [exec, execPlain, MachState.pop, hsp, hload, hret, MachState.setReg, ready.running]

/-- The machine runs a patched `call` as a call of its symbol's address. -/
private theorem callAt_step {site : StepAt} {sym : String} {addr : Nat}
    (ready : StepAtReady site (.call sym)) (symbol : site.placement.symbolAddr sym = some addr) :
    step site.env site.state =
      match cEntryAt site.env addr with
      | some entry =>
        callC site.env site.state entry (codeAddr site.placement site.asm (site.pc + 1))
      | none =>
        (site.state.push (codeAddr site.placement site.asm (site.pc + 1))).map
          ({ · with rip := BitVec.ofNat 64 addr }) := by
  obtain ⟨bytes, code⟩ := assembledAt ready.placed
  rw [X64.call_step
      ⟨site.env, ⟨site.placement, site.instrs, site.asm, bytes⟩, site.state, site.pc, sym, addr⟩
      ⟨code.assembled, code.patched, code.placed, ready.get, symbol, ready.running, ready.rip⟩]
  simp only [exec, ready.rip, codeAddr, callRel_target, cEntryAt]
  cases List.find? (fun x => x.addr == (BitVec.ofNat 64 addr).toNat) site.env.cEntries
  · cases site.state.push _ <;> rfl
  · rfl

/-- Outcome of stepping a `call` to Millipede code. This is proof-only evidence. -/
public structure CallOut (site : StepAt) (addr : Nat) (sp : BitVec 64) (next : MachState) :
    Prop where
  /-- one machine step reaches `next` -/
  stepped : step site.env site.state = some next
  /-- `rip` enters `addr` -/
  rip : next.rip = BitVec.ofNat 64 addr
  /-- `rsp` drops by 8 bytes -/
  rsp : next.regs .rsp = some (sp - BitVec.ofNat 64 8)
  /-- the pushed word at `[rsp]` is the return address -/
  retLoad : next.load 8 (Sel.slotMem 0) = some (codeAddr site.placement site.asm (site.pc + 1))
  /-- argument and callee-saved registers are preserved -/
  keptRegs :
    ∀ hiddenResult r,
      r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ Reg.rbp :: calleeSaved →
        next.regs r = site.state.regs r
  /-- bytes outside the pushed return slot are preserved -/
  bytes : ∀ a, inRange (sp.toNat - 8) 8 a = false → next.mem.bytes a = site.state.mem.bytes a
  /-- memory regions are preserved -/
  regions : next.mem.regions = site.state.mem.regions
  /-- no byte is undefined -/
  defined : ∀ a, next.undef a = false
  /-- world state is unchanged -/
  world : next.world = site.state.world
  /-- the machine remains running -/
  running : next.exitStatus = none

/-- Preconditions for `call_step` calling a Millipede symbol `sym` at `addr`. This is proof-only
evidence. -/
public structure CallReady (site : StepAt) (sym : String) (addr : Nat) (sp : BitVec 64) : Prop where
  /-- `sym` resolves to `addr` in `site.placement` -/
  symbol : site.placement.symbolAddr sym = some addr
  /-- `addr` is not an external C entry -/
  notC : target.cCall site.env addr = none
  /-- `rsp` holds `sp` -/
  spHeld : site.state.regs .rsp = some sp
  /-- there is room below `sp` to push the 8-byte return address -/
  room : 8 ≤ sp.toNat
  /-- the pushed return slot is writable -/
  writable : site.state.mem.writable (sp.toNat - 8) 8 = true
  /-- no byte is undefined -/
  defined : ∀ a, site.state.undef a = false

/-- A call of code pushes the return address and enters the symbol's address. -/
public theorem call_step {site : StepAt} {sym : String} {addr : Nat} {sp : BitVec 64}
    (ready : StepAtReady site (.call sym)) (callReady : CallReady site sym addr sp) :
    ∃ next, CallOut site addr sp next := by
  have stepped := callAt_step ready callReady.symbol
  have hwr := callReady.writable
  have room := callReady.room
  rw [← toNat_sub_eight room] at hwr
  rw [show cEntryAt site.env addr = none by simpa [target] using callReady.notC,
    push_eq _ callReady.spHeld hwr] at stepped
  have held :
    (calleeEntry site.state sp (codeAddr site.placement site.asm (site.pc + 1)) addr).regs .rsp =
      some (sp - 8) := by
    simp [calleeEntry, stored, MachState.markBytes, MachState.setReg]
  refine
    ⟨calleeEntry site.state sp (codeAddr site.placement site.asm (site.pc + 1)) addr, stepped, rfl,
      held, ?_, ?_, ?_, rfl, fun a => by
      simp [calleeEntry, stored, MachState.markBytes, MachState.setReg, callReady.defined], rfl,
      ready.running⟩
  · rw [Sel.slotMem, load_at_rsp held (by omega), calleeEntry_loadAt]
    simp only [Nat.add_zero]
    rw [loadAt_stored_same8 (site.state.setReg .rsp (sp - 8)) _ hwr]
    rfl
  · intro b (r : Reg) hr
    have hne : r ≠ .rsp :=
      (by decide : ∀ r ∈ argRegs ++ Reg.rbp :: calleeSaved, r ≠ .rsp) r
        (List.mem_append.mpr (by cases b <;> exact hr))
    simp [calleeEntry, stored, MachState.markBytes, MachState.setReg, hne]
  · intro a ha
    have hsub := toNat_sub_eight room
    have hne : ¬((sp - 8).toNat ≤ a ∧ a < (sp - 8).toNat + 8) := by
      simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
      rw [hsub]
      omega
    show
      (site.state.mem.writeNat (sp - 8).toNat 8
              (codeAddr site.placement site.asm (site.pc + 1)).toNat).bytes
          a =
        site.state.mem.bytes a
    rw [SelTarget.writeNat_bytes]
    simp only [hne, ite_false]

/-! ## A call of C -/

/-- The machine writes the answer on its memory and leaves every defined byte defined. -/
private theorem writeBuffers_eq (args : List Nat) :
    ∀ (bufs : List Buffer) (state : MachState) (out : List UInt8),
      ∃ undef : Nat → Bool,
        state.writeBuffers args bufs out =
            { state with
              mem := state.mem.writeBuffers args bufs out, undef } ∧
          ((∀ a, state.undef a = false) → ∀ a, undef a = false)
  | [], state, _ => ⟨state.undef, rfl, fun h => h⟩
  | buf :: bufs, state, out => by
    obtain ⟨undef, eq, defined⟩ :=
      writeBuffers_eq args bufs
        { state.markBytes (buf.addr args) buf.len false with
          mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) }
        (out.drop buf.len)
    exact
      ⟨undef, by
        simp only [MachState.writeBuffers]
        rw [eq]
        rfl, fun h =>
        defined fun a => by
          simp only [MachState.markBytes]
          split <;> simp [h]⟩

/-- The machine's `callC` reads the argument words that `ArgsAt` places. -/
private theorem callC_args {state : MachState} {sp : BitVec 64} {args : List (BitVec 64)}
    (argsAt : target.ArgsAt false state sp args) :
    (cArgRegs.take args.length).mapM state.regs = some (args.take argRegs.length) ∧
      (List.range (args.length - cArgRegs.length)).mapM
          (fun i => (state.loadAt 8 (sp + BitVec.ofNat 64 (8 * i)).toNat).bind fun word => word) =
        some (args.drop argRegs.length) := by
  have hcLen : cArgRegs.length = 6 := rfl
  have haLen : argRegs.length = 6 := rfl
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [hcLen, haLen, Nat.min_comm], fun i h h' => by
          simp only [List.getElem_take]
          exact
            argsAt.regArgs i
              (by
                show i < argRegs.length
                simp only [List.length_take, hcLen] at h
                omega)
              (by
                show i < args.length
                simp only [List.length_take, haLen] at h'
                omega)⟩,
      mapM_some_iff.mpr
        ⟨by simp [hcLen, haLen], fun i h h' => by
          simp only [List.getElem_range, List.getElem_drop]
          have hhi : i < args.length - 6 := by simpa [hcLen] using h
          have load :=
            argsAt.stackArgs (argRegs.length + i)
              (by
                show argRegs.length + i < args.length
                omega)
              (by
                show argRegs.length ≤ argRegs.length + i
                omega)
          have hconv : (target.kit.conv.argRegs false).length = argRegs.length := rfl
          rw [hconv, show argRegs.length + i - argRegs.length = i by omega] at load
          have hload :
            ((state.loadAt 8 (sp + BitVec.ofNat 64 (8 * i)).toNat).bind fun word => word) =
              target.wordAt state sp (target.wordBytes * i) := by
            simp only [MachState.loadAt, target, Option.bind_eq_bind, Option.pure_def,
              Option.bind_assoc, Option.bind_some]
            rfl
          exact hload.trans load⟩⟩

/-- Intermediate data for proving `target.ExitOk` after a C call's buffer writes. This is data. -/
private structure CCallAnswerData where
  /-- C entry descriptor -/
  entry : CEntry
  /-- pre-call machine state -/
  state : MachState
  /-- pre-call stack pointer -/
  sp : BitVec 64
  /-- return address pushed by the call -/
  retAddr : BitVec 64
  /-- linear memory before the call -/
  linMem : Memory
  /-- bytes hidden from the linear view -/
  hidden : Nat → Bool
  /-- argument words as naturals -/
  words : List Nat
  /-- syscall buffers descriptor for the call -/
  buffers : SyscallBuffers
  /-- extern call answer and updated world -/
  extern : ExternOutcome
  /-- undefinedness function produced by `writeBuffers_eq` -/
  undef : Nat → Bool

/-- Memory produced by writing the C call's output buffers into the pushed state. -/
private def CCallAnswerData.answeredMem (d : CCallAnswerData) : Memory :=
  (stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr).mem.writeBuffers d.words
    d.buffers.writes d.extern.answer.bytesOut

/-- Post-call machine state built from `CCallAnswerData`. -/
private def ccallNextState (d : CCallAnswerData) : MachState :=
  let pushed : MachState := stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr
  let answered : MachState :=
    { pushed with
      mem := d.answeredMem, undef := d.undef }
  let returned : MachState := (answered.forgetRegs callerSavedRegs).setReg .rsp d.sp
  let result : Nat := d.extern.answer.result
  let withResult : MachState :=
    if d.entry.hiddenResult then returned.setReg .rax (BitVec.ofNat 64 (d.words.headD 0))
    else
      if d.entry.resultWords = 2 then
        (returned.setReg .rax (BitVec.ofNat 64 result)).setReg .rdx
          (BitVec.ofNat 64 (result / 2 ^ 64))
      else returned.setReg .rax (BitVec.ofNat 64 result)
  { withResult with
    world := d.extern.world, flags := Flags.undefined, rip := d.retAddr }

/-- State projections of `ccallNextState` that do not depend on `hiddenResult` or `resultWords`. -/
private theorem ccallNextState_proj (d : CCallAnswerData) :
    (ccallNextState d).mem = d.answeredMem ∧
      (ccallNextState d).undef = d.undef ∧
      (ccallNextState d).exitStatus = d.state.exitStatus ∧
      (ccallNextState d).regs .rsp = some d.sp ∧
      ∀ reg ∈ Reg.rbp :: calleeSaved, (ccallNextState d).regs reg = d.state.regs reg := by
  have hkeptReg :
    ∀ reg ∈ Reg.rbp :: calleeSaved,
      reg ∉ callerSavedRegs ∧ reg ≠ .rsp ∧ reg ≠ .rax ∧ reg ≠ .rdx := by
    decide
  by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
    refine
      ⟨by simp [ccallNextState, hres, two, MachState.setReg, MachState.forgetRegs], by
        simp [ccallNextState, hres, two, MachState.setReg, MachState.forgetRegs], by
        simp [ccallNextState, hres, two, stored, MachState.markBytes, MachState.setReg,
          MachState.forgetRegs],
        by simp [ccallNextState, hres, two, MachState.setReg], fun reg hr => by
        have hk := hkeptReg reg hr
        simp [ccallNextState, stored, MachState.markBytes, MachState.setReg, MachState.forgetRegs,
          hres, two, hk]⟩

/-- Result registers of `ccallNextState` match `cResults`. -/
private theorem ccallNextState_results (d : CCallAnswerData) :
    ∀ j (h : j < (cResults d.entry d.words d.extern.answer.result).length)
      (h' : j < target.kit.conv.results.length),
      (ccallNextState d).regs target.kit.conv.results[j] =
        some (cResults d.entry d.words d.extern.answer.result)[j] := by
  intro j h h'
  rcases j with _ | _ | j
  · show (ccallNextState d).regs .rax = some (cResults d.entry d.words d.extern.answer.result)[0]
    rcases hw : d.entry.resultWords with _ | n
    · simp [cResults, hw] at h
    · by_cases hres : d.entry.hiddenResult = true <;> by_cases two : n + 1 = 2 <;>
        simp [ccallNextState, cResults, hres, hw, two, MachState.setReg]
  · show (ccallNextState d).regs .rdx = some (cResults d.entry d.words d.extern.answer.result)[1]
    by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2
    all_goals simp only [cResults, hres, two, ite_true, ite_false, Bool.false_eq_true] at h ⊢
    · have hle : (List.take 2 [BitVec.ofNat 64 (d.words.headD 0)]).length ≤ 1 := by simp
      omega
    · have hle :
        (List.take d.entry.resultWords [BitVec.ofNat 64 (d.words.headD 0)]).length ≤ 1 := by
        rw [List.length_take, List.length_singleton]
        exact Nat.min_le_right _ _
      omega
    · simp [ccallNextState, hres, two, MachState.setReg]
    · have hle :
        (List.take d.entry.resultWords [BitVec.ofNat 64 d.extern.answer.result]).length ≤ 1 := by
        rw [List.length_take, List.length_singleton]
        exact Nat.min_le_right _ _
      omega
  · exact absurd h' (Nat.not_lt.mpr (Nat.le_add_left 2 j))

/-- Preconditions on `CCallAnswerData` for constructing `target.ExitOk`. This is proof-only
evidence. -/
private structure CCallAnswerReady (d : CCallAnswerData) : Prop where
  /-- the pre-call state is running -/
  running : d.state.exitStatus = none
  /-- there is room below `d.sp` for the pushed return address -/
  room : 8 ≤ d.sp.toNat
  /-- every byte in the pre-call state is defined -/
  defined : ∀ a, d.state.undef a = false
  /-- linear memory agrees with machine memory outside hidden bytes and the return slot -/
  view : MemView d.linMem d.state.mem (fun a => d.hidden a || inRange (d.sp.toNat - 8) 8 a)
  /-- all C call buffers are accessible in linear memory -/
  access : d.buffers.accessible d.words d.linMem = true
  /-- buffer writes preserve definedness of every byte -/
  writtenDefined :
    (∀ a, (stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr).undef a = false) →
      ∀ a, d.undef a = false

/-- Memory-byte agreement of `ccallNextState d` outside the pushed return slot. -/
private theorem ccall_exitOk_mem {d : CCallAnswerData} (ready : CCallAnswerReady d) :
    ∀ a,
      inRange ((d.sp - BitVec.ofNat 64 8).toNat + target.retBytes - 8) 8 a = false →
        (target.mem (ccallNextState d)).bytes a =
          if d.hidden a = true then (target.mem d.state).bytes a
          else
            (d.linMem.writeBuffers d.words d.buffers.writes d.extern.answer.bytesOut).bytes a := by
  intro a outside
  have hmemEq' : target.mem (ccallNextState d) = d.answeredMem := (ccallNextState_proj d).1
  have hsub := toNat_sub_eight ready.room
  let pushed : MachState := stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr
  rw [hmemEq']
  have hout : inRange ((d.sp - 8).toNat + 8 - 8) 8 a = false := outside
  rw [hsub] at hout
  simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hout
  have kept : pushed.mem.bytes a = d.state.mem.bytes a :=
    SelTarget.writeNat_bytes_apart _ _
      (by
        rw [hsub]
        omega)
  cases hh : d.hidden a
  · simp only [Bool.false_eq_true, ite_false]
    exact
      (writeBuffers_bytes d.words a d.buffers.writes _ d.linMem _).2.2
        (kept.trans
          (ready.view.agree a
            (by
              simp [hh, inRange]
              omega)))
  · simp only [ite_true]
    exact
      ((writeBuffers_bytes d.words a d.buffers.writes _ d.linMem _).2.1 fun buf hbuf inside => by
            have hv :=
              SelTarget.MemView.visibleOfWritable ready.view
                (SyscallBuffers.writes_writable ready.access buf hbuf) ⟨inside.1, inside.2⟩
            simp [hh] at hv).trans
        kept

/-- Constructing `target.ExitOk` for `ccallNextState d`. -/
private theorem ccall_exitOk {d : CCallAnswerData} (ready : CCallAnswerReady d) :
    let outcome : CallOutcome 64 :=
      { world := d.extern.world
        mem := d.linMem.writeBuffers d.words d.buffers.writes d.extern.answer.bytesOut
        results := cResults d.entry d.words d.extern.answer.result }
    target.ExitOk d.state (d.sp - BitVec.ofNat 64 8) d.retAddr 8 d.hidden outcome
      (ccallNextState d) := by
  intro outcome
  obtain ⟨hmemEq, hundefEq, hrest⟩ := ccallNextState_proj d
  obtain ⟨hexitEq, hrspEq, hkeptEq⟩ := hrest
  have hmemEq' : target.mem (ccallNextState d) = d.answeredMem := hmemEq
  have hundefEq' : target.undef (ccallNextState d) = d.undef := hundefEq
  let pushed : MachState := stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr
  have linRegions :=
    (writeBuffers_bytes d.words 0 d.buffers.writes d.linMem d.linMem d.extern.answer.bytesOut).1
  have regions : d.answeredMem.regions = d.state.mem.regions :=
    (writeBuffers_bytes d.words 0 d.buffers.writes pushed.mem d.linMem d.extern.answer.bytesOut).1
  have hdef : ∀ a, d.undef a = false :=
    ready.writtenDefined fun a => by
      simp [stored, MachState.markBytes, MachState.setReg, ready.defined]
  refine
    { pc := rfl
      running := hexitEq.trans ready.running
      spKept := by
        show (ccallNextState d).regs .rsp = some (d.sp - 8#64 + 8#64)
        rw [BitVec.sub_add_cancel]
        exact hrspEq
      kept := hkeptEq
      results := ccallNextState_results d
      world := rfl
      mem := ccall_exitOk_mem ready
      regions := by
        rw [hmemEq', regions]
        rfl
      defined := fun a => by
        rw [hundefEq']
        exact hdef a
      readable := fun a h => by
        rw [hmemEq']
        rw [Memory.readable, linRegions] at h
        obtain ⟨readable, visible⟩ := ready.view.readable a h
        simp only [Bool.or_eq_false_iff] at visible
        exact ⟨by simpa [Memory.readable, regions] using readable, visible.1⟩
      writable := fun a h => by
        rw [hmemEq']
        rw [Memory.writable, linRegions] at h
        simpa [Memory.writable, regions] using ready.view.writable a h }

/-- Preconditions for `ccall_step` calling external C symbol `sym` at `addr`. This is proof-only
evidence. -/
public structure CCallReady (site : StepAt) (sym : String) (addr : Nat) (sp : BitVec 64)
    (meaning : World → List (BitVec 64) → Memory → Option (CallOutcome 64))
    (args : List (BitVec 64)) (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome 64) :
    Prop where
  /-- `sym` resolves to `addr` in `site.placement` -/
  symbol : site.placement.symbolAddr sym = some addr
  /-- `addr` is registered as external C entry `meaning` -/
  cCall : target.cCall site.env addr = some meaning
  /-- `rsp` holds `sp` -/
  spHeld : site.state.regs .rsp = some sp
  /-- `sp` is 16-byte aligned -/
  aligned : sp.toNat % 16 = 0
  /-- there is room below `sp` for the return address -/
  room : 8 ≤ sp.toNat
  /-- the pushed return slot is writable -/
  writable : site.state.mem.writable (sp.toNat - 8) 8 = true
  /-- no byte is undefined -/
  defined : ∀ a, site.state.undef a = false
  /-- arguments are placed according to the SysV ABI -/
  argsAt : target.ArgsAt false site.state sp args
  /-- linear memory agrees with machine memory outside hidden bytes and the return slot -/
  view : MemView linMem site.state.mem (fun a => hidden a || inRange (sp.toNat - 8) 8 a)
  /-- the C call meaning evaluates to `outcome` -/
  meaningOk : meaning site.state.world args linMem = some outcome

/-- A call of C makes the call in one step, returning as its meaning says. -/
public theorem ccall_step {site : StepAt} {sym : String} {addr : Nat} {sp : BitVec 64}
    (ready : StepAtReady site (.call sym)) :
    ∀ {meaning : World → List (BitVec 64) → Memory → Option (CallOutcome 64)}
      {args : List (BitVec 64)} {linMem : Memory} {hidden : Nat → Bool} {outcome : CallOutcome 64},
      CCallReady site sym addr sp meaning args linMem hidden outcome →
        ∃ next,
          step site.env site.state = some next ∧
            target.ExitOk site.state (sp - BitVec.ofNat 64 8)
              (codeAddr site.placement site.asm (site.pc + 1)) 8 hidden outcome next := by
  intro meaning args linMem hidden outcome callReady
  obtain ⟨entry, hentry, hmeaningEq⟩ :
    ∃ entry, cEntryAt site.env addr = some entry ∧ cCallMeaning site.env.oracle entry = meaning :=
    by simpa [target] using callReady.cCall
  have meaningOk := callReady.meaningOk
  rw [← hmeaningEq] at meaningOk
  simp only [cCallMeaning] at meaningOk
  split at meaningOk <;> simp only [Option.some.injEq, reduceCtorEq] at meaningOk
  obtain ⟨count, access⟩ := ‹_ ∧ _›
  obtain ⟨regs, stack⟩ := callC_args callReady.argsAt
  have hwr := callReady.writable
  rw [← toNat_sub_eight callReady.room] at hwr
  have hstep := callAt_step ready callReady.symbol
  rw [hentry] at hstep
  simp only [callC, callReady.spHeld, ← count, regs, stack, push_eq _ callReady.spHeld hwr,
    Option.bind_eq_bind, Option.bind_some, List.take_append_drop] at hstep
  obtain ⟨machAccess, inputs⟩ := SelTarget.view_buffers callReady.view access
  simp only [show (sp.toNat % 16 != 0) = false by simp [callReady.aligned], machAccess, inputs,
    show ∀ words, (entry.buffers words).definedIn words site.state = true by
        simp [SyscallBuffers.definedIn, MachState.anyUndef, callReady.defined],
    Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false] at hstep
  let retAddr := codeAddr site.placement site.asm (site.pc + 1)
  let words := args.map (·.toNat)
  let buffers := entry.buffers words
  let extern :=
    World.callExtern site.env.oracle site.state.world
      { name := .cfn entry.symbol
        args := keepWords buffers.addrArgs 0 (maskWords entry.argBytes words)
        bytesIn := buffers.inputs.flatMap fun buf => linMem.readBytes (buf.addr words) buf.len }
  let pushed : MachState := stored (site.state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat retAddr
  obtain ⟨undef, written, writtenDefined⟩ :=
    writeBuffers_eq words buffers.writes pushed extern.answer.bytesOut
  rw [← meaningOk]
  let d : CCallAnswerData :=
    ⟨entry, site.state, sp, retAddr, linMem, hidden, words, buffers, extern, undef⟩
  refine
    ⟨ccallNextState d, ?_,
      ccall_exitOk (d := d)
        ⟨ready.running, callReady.room, callReady.defined, callReady.view, access, writtenDefined⟩⟩
  rw [hstep]
  dsimp only [ccallNextState, CCallAnswerData.answeredMem, d]
  rw [written]
  by_cases hres : entry.hiddenResult = true <;> by_cases two : entry.resultWords = 2 <;>
    simp [pushed, retAddr, words, buffers, extern, MachState.stored, MachState.markBytes, hres, two]

end Millipede.X64.Sel
