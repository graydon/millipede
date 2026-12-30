module

public import Millipede.Target.X64.SelOkPieces
public import Millipede.Backend.SelSyscall

/-!
# x86-64's calls and returns for generic selection

`ret_step`, `call_step`, and `ccall_step` prove the fields of `SelTarget.Patterns` of the same
names, each one machine step at an assembled instruction; `callAt_step` reads a `call` through
`X64.call_step`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (codeAddr)
open MachState (stored loadAt_stored_same8)

/-- Inputs describing an assembled `ret` instruction step. This is data. -/
public structure RetSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- placement of the assembled image -/
  placement : Placement
  /-- instruction list before assembly -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : MachState
  /-- index of `ret` in `instrs` -/
  i : Nat
  /-- return address stored at `[rsp]` -/
  retAddr : BitVec 64
  /-- current stack pointer value -/
  sp : BitVec 64

/-- Preconditions for `ret_step`. This is proof-only evidence. -/
public structure RetReady (s : RetSite) : Prop where
  /-- the assembled function is placed in `s.state.mem` -/
  placed : target.Placed s.env s.placement s.instrs s.asm s.state.mem
  /-- `ret` sits at index `s.i` -/
  get : s.instrs[s.i]? = some .ret
  /-- `rip` points to instruction `s.i` -/
  rip : s.state.rip = codeAddr s.placement s.asm s.i
  /-- the machine is still running -/
  running : s.state.exitStatus = none
  /-- the word at `[rsp]` is `s.retAddr` -/
  retLoad : s.state.load 8 (Sel.slotMem 0) = some s.retAddr
  /-- `rsp` holds `s.sp` -/
  spHeld : s.state.regs .rsp = some s.sp

/-- Outcome of stepping an assembled `ret`. This is proof-only evidence. -/
public structure RetOut (s : RetSite) (next : MachState) : Prop where
  /-- one machine step reaches `next` -/
  stepped : step s.env s.state = some next
  /-- `rip` jumps to `s.retAddr` -/
  rip : next.rip = s.retAddr
  /-- `rsp` advances by 8 bytes -/
  rsp : next.regs .rsp = some (s.sp + BitVec.ofNat 64 8)
  /-- every register other than `rsp` is preserved -/
  regs : ∀ r, r ≠ .rsp → next.regs r = s.state.regs r
  /-- memory is unchanged -/
  mem : next.mem = s.state.mem
  /-- undefinedness marks are unchanged -/
  undef : next.undef = s.state.undef
  /-- world state is unchanged -/
  world : next.world = s.state.world
  /-- the machine remains running -/
  running : next.exitStatus = none

/-- A return pops the return address into `rip` in one step at an assembled `ret`. -/
public theorem ret_step {s : RetSite} (ready : RetReady s) : ∃ next, RetOut s next := by
  have hstep :=
    step_at
      { env := s.env
        placement := s.placement
        instrs := s.instrs
        asm := s.asm
        state := s.state
        pc := s.i
        instr := .ret
        expected := .plain .ret }
      { placed := ready.placed
        running := ready.running
        rip := ready.rip
        instrAt := ready.get
        notLabel := by simp
        noReloc := rfl
        expectedAt := rfl }
  have hret := ready.retLoad
  simp [MachState.load, MachState.addr, Sel.slotMem, ready.spHeld] at hret
  cases hload : s.state.loadAt 8 s.sp.toNat <;>
    simp only [hload, Option.bind_none, Option.bind_some, reduceCtorEq] at hret
  refine
    ⟨{ s.state.setReg .rsp (s.sp + 8) with rip := s.retAddr }, ?_, rfl, ?_, ?_, rfl, rfl, rfl,
      ready.running⟩
  · rw [hstep]
    simp [exec, execPlain, MachState.pop, ready.spHeld, hload, hret, MachState.setReg,
      ready.running]
  · simp [MachState.setReg]
  · intro r hne
    simp [MachState.setReg, hne]

/-- Inputs describing an assembled `call sym` instruction step. This is data. -/
public structure CallSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- placement of the assembled image -/
  placement : Placement
  /-- instruction list before assembly -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : MachState
  /-- index of `call sym` in `instrs` -/
  i : Nat
  /-- called symbol name -/
  sym : String
  /-- resolved target address of `sym` -/
  addr : Nat
  /-- current stack pointer value -/
  sp : BitVec 64

/-- A `call` of `s.sym` placed at `s.addr`, at the state's `rip`. This is proof-only evidence. -/
private structure CallAt (s : CallSite) : Prop where
  /-- the function is placed -/
  placed : target.Placed s.env s.placement s.instrs s.asm s.state.mem
  /-- its instruction `s.i` is a call of `s.sym` -/
  get : s.instrs[s.i]? = some (.call s.sym)
  /-- the state is at that instruction -/
  rip : s.state.rip = codeAddr s.placement s.asm s.i
  /-- the process is running -/
  running : s.state.exitStatus = none
  /-- the symbol is placed at `s.addr` -/
  symbol : s.placement.symbolAddr s.sym = some s.addr

/-- The machine runs a patched `call` as a call of its symbol's address. -/
private theorem callAt_step {s : CallSite} (call : CallAt s) :
    step s.env s.state =
      match cEntryAt s.env s.addr with
      | some entry => callC s.env s.state entry (codeAddr s.placement s.asm (s.i + 1))
      | none =>
        (s.state.push (codeAddr s.placement s.asm (s.i + 1))).map
          ({ · with rip := BitVec.ofNat 64 s.addr }) := by
  obtain ⟨bytes, code⟩ := assembledAt call.placed
  rw [X64.call_step
      { env := s.env
        code := ⟨s.placement, s.instrs, s.asm, bytes⟩
        state := s.state
        index := s.i
        sym := s.sym
        addr := s.addr }
      { assembled := code.assembled
        patched := code.patched
        placed := code.placed
        instrAt := call.get
        symAddr := call.symbol
        running := call.running
        rip := call.rip }]
  simp only [exec, call.rip, codeAddr, callRel_target, cEntryAt]
  cases List.find? (fun x => x.addr == (BitVec.ofNat 64 s.addr).toNat) s.env.cEntries
  · cases s.state.push _ <;> rfl
  · rfl

/-- Preconditions for `call_step` on a Millipede code target. This is proof-only evidence. -/
public structure CallReady (s : CallSite) : Prop where
  /-- the function is placed at `s.i` with `call s.sym` -/
  placed : target.Placed s.env s.placement s.instrs s.asm s.state.mem
  /-- `call s.sym` sits at `s.i` -/
  get : s.instrs[s.i]? = some (.call s.sym)
  /-- `rip` points to `s.i` -/
  rip : s.state.rip = codeAddr s.placement s.asm s.i
  /-- the machine is still running -/
  running : s.state.exitStatus = none
  /-- `s.sym` resolves to `s.addr` -/
  symbol : s.placement.symbolAddr s.sym = some s.addr
  /-- `s.addr` is not a C entry -/
  notC : target.cCall s.env s.addr = none
  /-- `rsp` holds `s.sp` -/
  spHeld : s.state.regs .rsp = some s.sp
  /-- `s.sp` is 16-byte aligned -/
  aligned : s.sp.toNat % 16 = 0
  /-- there are at least 8 bytes below `s.sp` -/
  room : 8 ≤ s.sp.toNat
  /-- the return-address slot below `s.sp` is writable -/
  writable : s.state.mem.writable (s.sp.toNat - 8) 8 = true
  /-- no byte is undefined -/
  defined : ∀ a, s.state.undef a = false

/-- Outcome of stepping a `call` to Millipede code. This is proof-only evidence. -/
public structure CallOut (s : CallSite) (next : MachState) : Prop where
  /-- one machine step reaches `next` -/
  stepped : step s.env s.state = some next
  /-- `rip` enters `s.addr` -/
  rip : next.rip = BitVec.ofNat 64 s.addr
  /-- `rsp` drops by 8 bytes -/
  rsp : next.regs .rsp = some (s.sp - BitVec.ofNat 64 8)
  /-- the pushed word at `[rsp]` is the return address -/
  retLoad : next.load 8 (Sel.slotMem 0) = some (codeAddr s.placement s.asm (s.i + 1))
  /-- argument and callee-saved registers are preserved -/
  keptRegs :
    ∀ hiddenResult r,
      r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ Reg.rbp :: calleeSaved →
        next.regs r = s.state.regs r
  /-- bytes outside the pushed return slot are preserved -/
  bytes : ∀ a, inRange (s.sp.toNat - 8) 8 a = false → next.mem.bytes a = s.state.mem.bytes a
  /-- memory regions are preserved -/
  regions : next.mem.regions = s.state.mem.regions
  /-- no byte is undefined -/
  defined : ∀ a, next.undef a = false
  /-- world state is unchanged -/
  world : next.world = s.state.world
  /-- the machine remains running -/
  running : next.exitStatus = none

/-- A call of code pushes the return address and enters the symbol's address. -/
public theorem call_step {s : CallSite} (ready : CallReady s) : ∃ next, CallOut s next := by
  have stepped := callAt_step ⟨ready.placed, ready.get, ready.rip, ready.running, ready.symbol⟩
  have writable := ready.writable
  rw [← toNat_sub_eight ready.room] at writable
  rw [show cEntryAt s.env s.addr = none by simpa [target] using ready.notC,
    push_eq _ ready.spHeld writable] at stepped
  have hfacts := calleeEntry_facts s.state s.sp (codeAddr s.placement s.asm (s.i + 1)) s.addr
  have held :
    (calleeEntry s.state s.sp (codeAddr s.placement s.asm (s.i + 1)) s.addr).regs .rsp =
      some (s.sp - 8) := by
    simp [calleeEntry, stored, MachState.markBytes, MachState.setReg]
  refine
    ⟨calleeEntry s.state s.sp (codeAddr s.placement s.asm (s.i + 1)) s.addr,
      { stepped
        rip := rfl
        rsp := held
        retLoad := by
          rw [Sel.slotMem, load_at_rsp held (by omega), calleeEntry_loadAt]
          simp only [Nat.add_zero]
          rw [loadAt_stored_same8 (s.state.setReg .rsp (s.sp - 8)) _ writable]
          rfl
        keptRegs := fun b (r : Reg) hr => by
          have hne : r ≠ .rsp :=
            (by decide : ∀ r ∈ argRegs ++ Reg.rbp :: calleeSaved, r ≠ .rsp) r
              (List.mem_append.mpr (by cases b <;> exact hr))
          simp [calleeEntry, stored, MachState.markBytes, MachState.setReg, hne]
        bytes := fun a ha => by
          have hsub := toNat_sub_eight ready.room
          have hne : ¬((s.sp - 8).toNat ≤ a ∧ a < (s.sp - 8).toNat + 8) := by
            simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
            rw [hsub]
            omega
          show
            (s.state.mem.writeNat (s.sp - 8).toNat 8
                    (codeAddr s.placement s.asm (s.i + 1)).toNat).bytes
                a =
              s.state.mem.bytes a
          rw [SelTarget.writeNat_bytes]
          simp only [hne, ite_false]
        regions := rfl
        defined := fun a => by
          simp [calleeEntry, stored, MachState.markBytes, MachState.setReg, ready.defined]
        world := rfl
        running := ready.running }⟩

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
  have regArgs :
    ∀ i (h : i < argRegs.length) (h' : i < args.length), state.regs argRegs[i] = some args[i] :=
    argsAt.regArgs
  have stackArgs :
    ∀ i (h : i < args.length),
      argRegs.length ≤ i →
        target.load8 state (sp + BitVec.ofNat 64 (8 * (i - argRegs.length))).toNat = some args[i] :=
    argsAt.stackArgs
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [cArgRegs, argRegs, Nat.min_comm], fun i h h' => by
          simp only [List.getElem_take]
          exact
            regArgs i
              (by
                simp [cArgRegs] at h
                simp [argRegs]
                omega)
              (by
                simp at h'
                omega)⟩,
      mapM_some_iff.mpr
        ⟨by simp [cArgRegs, argRegs], fun i h h' => by
          simp only [List.getElem_range, List.getElem_drop]
          have load :=
            stackArgs (argRegs.length + i)
              (by
                simp at h'
                omega)
              (by omega)
          rw [show argRegs.length + i - argRegs.length = i by omega] at load
          rw [← load]
          simp only [MachState.loadAt, SelTarget.load8, Option.bind_eq_bind, Option.pure_def,
            Option.bind_assoc, Option.bind_some]
          rfl⟩⟩

/-- Inputs describing an assembled `call sym` to a C entry. This is data. -/
public structure CCallSpec where
  /-- call site information -/
  call : CallSite
  /-- semantic meaning of the C entry -/
  meaning : World → List (BitVec 64) → Memory → Option (CallOutcome 64)
  /-- argument words passed to the C entry -/
  args : List (BitVec 64)
  /-- linear memory view before the call -/
  linMem : Memory
  /-- bytes hidden from the linear memory view -/
  hidden : Nat → Bool
  /-- semantic call outcome -/
  outcome : CallOutcome 64

/-- Preconditions for `ccall_step`. This is proof-only evidence. -/
public structure CCallReady (spec : CCallSpec) : Prop where
  /-- the function is placed in `spec.call.state.mem` -/
  placed :
    target.Placed spec.call.env spec.call.placement spec.call.instrs spec.call.asm
      spec.call.state.mem
  /-- `call spec.call.sym` sits at `spec.call.i` -/
  get : spec.call.instrs[spec.call.i]? = some (.call spec.call.sym)
  /-- `rip` points to `spec.call.i` -/
  rip : spec.call.state.rip = codeAddr spec.call.placement spec.call.asm spec.call.i
  /-- the machine is still running -/
  running : spec.call.state.exitStatus = none
  /-- `spec.call.sym` resolves to `spec.call.addr` -/
  symbol : spec.call.placement.symbolAddr spec.call.sym = some spec.call.addr
  /-- `spec.call.addr` resolves to `spec.meaning` -/
  cCall : target.cCall spec.call.env spec.call.addr = some spec.meaning
  /-- `rsp` holds `spec.call.sp` -/
  spHeld : spec.call.state.regs .rsp = some spec.call.sp
  /-- `spec.call.sp` is 16-byte aligned -/
  aligned : spec.call.sp.toNat % 16 = 0
  /-- there are at least 8 bytes below `spec.call.sp` -/
  room : 8 ≤ spec.call.sp.toNat
  /-- the return-address slot below `spec.call.sp` is writable -/
  writable : spec.call.state.mem.writable (spec.call.sp.toNat - 8) 8 = true
  /-- no byte is undefined -/
  defined : ∀ a, spec.call.state.undef a = false
  /-- `rbp` and callee-saved registers hold values -/
  kept : ∀ r ∈ Reg.rbp :: calleeSaved, (spec.call.state.regs r).isSome
  /-- arguments are laid out per the C convention -/
  argsAt : target.ArgsAt false spec.call.state spec.call.sp spec.args
  /-- linear memory agrees with machine memory outside `spec.hidden` and the return slot -/
  view :
    MemView spec.linMem spec.call.state.mem
      (fun a => spec.hidden a || inRange (spec.call.sp.toNat - 8) 8 a)
  /-- `spec.meaning` produces `spec.outcome` -/
  meaningOk : spec.meaning spec.call.state.world spec.args spec.linMem = some spec.outcome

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

/-- Memory and state invariants needed to build `target.ExitOk` after writing C call output
buffers. This is proof-only evidence. -/
private structure CCallAnswerReady (d : CCallAnswerData) : Prop where
  /-- the machine was running -/
  running : d.state.exitStatus = none
  /-- there are at least 8 bytes below `d.sp` -/
  room : 8 ≤ d.sp.toNat
  /-- every byte in `d.state` was defined -/
  defined : ∀ a, d.state.undef a = false
  /-- linear memory agreed with `d.state.mem` outside `d.hidden` and the return slot -/
  view : MemView d.linMem d.state.mem (fun a => d.hidden a || inRange (d.sp.toNat - 8) 8 a)
  /-- buffers satisfy `accessible` in `d.linMem` -/
  access : d.buffers.accessible d.words d.linMem = true
  /-- `d.undef` stays false when the pushed state has all bytes defined -/
  writtenDefined :
    (∀ a, (stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr).undef a = false) →
      ∀ a, d.undef a = false

/-- Post-call machine state built from `CCallAnswerData`. -/
private def ccallNextState (d : CCallAnswerData) : MachState :=
  let pushed : MachState := stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr
  let answered : MachState :=
    { pushed with
      mem := pushed.mem.writeBuffers d.words d.buffers.writes d.extern.answer.bytesOut
      undef := d.undef }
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

/-- Memory and region obligations established for `ccallNextState`. This is proof-only evidence. -/
private structure CCallMemOut (d : CCallAnswerData) (answeredMem linOut : Memory) : Prop where
  /-- bytes outside the popped return slot agree with `d.state` on hidden bytes and `linOut`
  elsewhere -/
  mem :
    ∀ a,
      inRange ((d.sp - 8).toNat + 8 - 8) 8 a = false →
        answeredMem.bytes a = if d.hidden a then d.state.mem.bytes a else linOut.bytes a
  /-- memory regions are preserved -/
  regions : answeredMem.regions = d.state.mem.regions
  /-- readable Lin bytes remain readable and visible -/
  readable : ∀ a, linOut.readable a 1 = true → answeredMem.readable a 1 = true ∧ d.hidden a = false
  /-- writable Lin bytes remain writable -/
  writable : ∀ a, linOut.writable a 1 = true → answeredMem.writable a 1 = true

/-- `ccallNextState` preserves memory regions, readability, writability, and bytes outside the return
slot. -/
private theorem ccall_exitOk_mem {d : CCallAnswerData} (r : CCallAnswerReady d) :
    let pushed : MachState := stored (d.state.setReg .rsp (d.sp - 8)) 8 (d.sp - 8).toNat d.retAddr
    let answeredMem : Memory :=
      pushed.mem.writeBuffers d.words d.buffers.writes d.extern.answer.bytesOut
    let linOut : Memory := d.linMem.writeBuffers d.words d.buffers.writes d.extern.answer.bytesOut
    CCallMemOut d answeredMem linOut := by
  intro pushed answeredMem linOut
  have hsub := toNat_sub_eight r.room
  have linRegions :=
    (writeBuffers_bytes d.words 0 d.buffers.writes d.linMem d.linMem d.extern.answer.bytesOut).1
  have regions : answeredMem.regions = d.state.mem.regions :=
    (writeBuffers_bytes d.words 0 d.buffers.writes pushed.mem d.linMem d.extern.answer.bytesOut).1
  refine ⟨fun a outside => ?_, regions, fun a h => ?_, fun a h => ?_⟩
  · simp only [hsub, inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at outside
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
            (r.view.agree a
              (by
                simp [hh, inRange]
                omega)))
    · simp only [ite_true]
      exact
        ((writeBuffers_bytes d.words a d.buffers.writes _ d.linMem _).2.1 fun buf hbuf inside => by
              have hv :=
                SelTarget.MemView.visibleOfWritable r.view
                  (SyscallBuffers.writes_writable r.access buf hbuf) ⟨inside.1, inside.2⟩
              simp [hh] at hv).trans
          kept
  · rw [Memory.readable, linRegions] at h
    obtain ⟨readable, visible⟩ := r.view.readable a h
    simp only [Bool.or_eq_false_iff] at visible
    exact ⟨by simpa [Memory.readable, regions] using readable, visible.1⟩
  · rw [Memory.writable, linRegions] at h
    simpa [Memory.writable, regions] using r.view.writable a h

/-- Result registers of `ccallNextState` match `cResults`. -/
private theorem ccall_exitOk_results (d : CCallAnswerData) :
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

/-- Constructing `target.ExitOk` for `ccallNextState d`. -/
private theorem ccall_exitOk {d : CCallAnswerData} (r : CCallAnswerReady d) :
    let outcome : CallOutcome 64 :=
      { world := d.extern.world
        mem := d.linMem.writeBuffers d.words d.buffers.writes d.extern.answer.bytesOut
        results := cResults d.entry d.words d.extern.answer.result }
    target.ExitOk d.state (d.sp - BitVec.ofNat 64 8) d.retAddr 8 d.hidden outcome
      (ccallNextState d) := by
  intro outcome
  have hmemAll := ccall_exitOk_mem r
  have hdef : ∀ a, d.undef a = false :=
    r.writtenDefined fun a => by simp [stored, MachState.markBytes, MachState.setReg, r.defined]
  have hkeptReg :
    ∀ reg ∈ Reg.rbp :: calleeSaved,
      reg ∉ callerSavedRegs ∧ reg ≠ .rsp ∧ reg ≠ .rax ∧ reg ≠ .rdx := by
    decide
  refine
    { pc := rfl
      running := by
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simpa [target, ccallNextState, hres, two, stored, MachState.markBytes, MachState.setReg,
            MachState.forgetRegs] using r.running
      spKept := by
        show (ccallNextState d).regs .rsp = some (d.sp - 8#64 + 8#64)
        rw [BitVec.sub_add_cancel]
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simp [ccallNextState, hres, two, MachState.setReg]
      kept := fun (reg : Reg) hr => by
        have hk := hkeptReg reg hr
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simp [target, ccallNextState, stored, MachState.markBytes, MachState.setReg,
            MachState.forgetRegs, hres, two, hk]
      results := ccall_exitOk_results d
      world := rfl
      mem := fun a outside => by
        have hm := hmemAll.mem a outside
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simpa [target, ccallNextState, outcome, hres, two, MachState.setReg,
            MachState.forgetRegs] using hm
      regions := by
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simpa [target, ccallNextState, hres, two, MachState.setReg, MachState.forgetRegs] using
            hmemAll.regions
      defined := fun a => by
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simpa [target, ccallNextState, hres, two, MachState.setReg, MachState.forgetRegs] using
            hdef a
      readable := fun a h => by
        have hr := hmemAll.readable a h
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simpa [target, ccallNextState, outcome, hres, two, MachState.setReg,
            MachState.forgetRegs] using hr
      writable := fun a h => by
        have hw := hmemAll.writable a h
        by_cases hres : d.entry.hiddenResult = true <;> by_cases two : d.entry.resultWords = 2 <;>
          simpa [target, ccallNextState, outcome, hres, two, MachState.setReg,
            MachState.forgetRegs] using hw }

/-- A call of C makes the call in one step, returning as its meaning says. -/
public theorem ccall_step {spec : CCallSpec} (ready : CCallReady spec) :
    ∃ next,
      step spec.call.env spec.call.state = some next ∧
        target.ExitOk spec.call.state (spec.call.sp - BitVec.ofNat 64 8)
          (codeAddr spec.call.placement spec.call.asm (spec.call.i + 1)) 8 spec.hidden spec.outcome
          next := by
  obtain ⟨entry, hentry, hmeaningEq⟩ :
    ∃ entry,
      cEntryAt spec.call.env spec.call.addr = some entry ∧
        cCallMeaning spec.call.env.oracle entry = spec.meaning :=
    by simpa [target] using ready.cCall
  have hmeaning := ready.meaningOk
  rw [← hmeaningEq] at hmeaning
  simp only [cCallMeaning] at hmeaning
  split at hmeaning <;> simp only [Option.some.injEq, reduceCtorEq] at hmeaning
  rename_i ok
  obtain ⟨count, access⟩ := ok
  obtain ⟨regs, stack⟩ := callC_args ready.argsAt
  have hsub := toNat_sub_eight ready.room
  have writable := ready.writable
  rw [← hsub] at writable
  have hstep := callAt_step ⟨ready.placed, ready.get, ready.rip, ready.running, ready.symbol⟩
  rw [hentry] at hstep
  simp only [callC, ready.spHeld, ← count, regs, stack, push_eq _ ready.spHeld writable,
    Option.bind_eq_bind, Option.bind_some, List.take_append_drop] at hstep
  obtain ⟨machAccess, inputs⟩ := SelTarget.view_buffers ready.view access
  simp only [show (spec.call.sp.toNat % 16 != 0) = false by simp [ready.aligned], machAccess,
    inputs,
    show ∀ words, (entry.buffers words).definedIn words spec.call.state = true by
        simp [SyscallBuffers.definedIn, MachState.anyUndef, ready.defined],
    Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false] at hstep
  let retAddr := codeAddr spec.call.placement spec.call.asm (spec.call.i + 1)
  let words := spec.args.map (·.toNat)
  let buffers := entry.buffers words
  let extern :=
    World.callExtern spec.call.env.oracle spec.call.state.world
      { name := .cfn entry.symbol
        args := keepWords buffers.addrArgs 0 (maskWords entry.argBytes words)
        bytesIn :=
          buffers.inputs.flatMap fun buf => spec.linMem.readBytes (buf.addr words) buf.len }
  let pushed : MachState :=
    stored (spec.call.state.setReg .rsp (spec.call.sp - 8)) 8 (spec.call.sp - 8).toNat retAddr
  obtain ⟨undef, written, writtenDefined⟩ :=
    writeBuffers_eq words buffers.writes pushed extern.answer.bytesOut
  rw [← hmeaning]
  let d : CCallAnswerData :=
    ⟨entry, spec.call.state, spec.call.sp, retAddr, spec.linMem, spec.hidden, words, buffers,
      extern, undef⟩
  refine
    ⟨ccallNextState d, ?_,
      ccall_exitOk (d := d)
        ⟨ready.running, ready.room, ready.defined, ready.view, access, writtenDefined⟩⟩
  rw [hstep]
  dsimp only [ccallNextState, d]
  rw [written]
  by_cases hres : entry.hiddenResult = true <;> by_cases two : entry.resultWords = 2 <;>
    simp [pushed, retAddr, words, buffers, extern, MachState.stored, MachState.markBytes, hres, two]

end Millipede.X64.Sel
