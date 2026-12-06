module

public import Millipede.Target.X64.SelCallPat

/-!
# The pattern of a system call

`syscall_pattern` proves that the pattern of a Lin `syscall` simulates Lin's step. The pattern
stores the registers live after the call to their save slots, moves the number and the arguments
to their registers at once, makes the call, copies the result to `r11`, loads the saved registers
back and stores the result to the destination. A call that ends the process ends the run there,
with Lin's events. `perform_view` shows that the call Lin makes on its view of memory is the
machine's, and `syscall_exec` runs the `syscall` instruction.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

open Millipede.Lin (Loc)

/-! ## A system call seen through Lin's view of memory -/

/-- A system call keeps the regions, gives one result word and appends one event, the call of the
number its first argument word holds. -/
theorem perform_shape {width : Nat} {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {mem : Memory} {args : List (Word width)} {out : CallOutcome width}
    (perform : spec.perform oracle world mem args = some out) :
    out.mem.regions = mem.regions ∧ ∃ number rest result call, args = number :: rest ∧
      out.results = [result] ∧ out.world = world ++ [call] ∧
      call.call.name = .syscall number.toNat := by
  unfold SyscallSpec.perform at perform
  split at perform
  · cases perform
  simp only at perform
  split at perform
  · cases perform
    exact ⟨by split <;> rfl, _, _, _, _, rfl, rfl, rfl, rfl⟩
  · cases perform

/-- The machine's outcome `out'` of a system call is Lin's outcome `out` seen through the view
that hides `hidden`, with the regions and the hidden bytes of the machine's memory before. This is
proof-only evidence. -/
structure SyscallView (out out' : CallOutcome 64) (machMem : Memory) (hidden : Nat → Bool) :
    Prop where
  /-- the same result words -/
  results : out'.results = out.results
  /-- the same events -/
  world : out'.world = out.world
  /-- Lin's memory after the call is a view of the machine's -/
  view : MemView out.mem out'.mem hidden
  /-- the regions are the machine's before the call -/
  regions : out'.mem.regions = machMem.regions
  /-- the hidden bytes are the machine's before the call -/
  hiddenKept : ∀ a, hidden a = true → out'.mem.bytes a = machMem.bytes a

/-- **A system call Lin makes on its view is the machine's.** When Lin's memory is a view of the
machine's, a system call that Lin's memory lets through is let through by the machine's, reads
the same bytes, and so makes the same event and writes the same answer, where Lin sees it. -/
theorem perform_view {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {linMem machMem : Memory} {hidden : Nat → Bool} (view : MemView linMem machMem hidden)
    {args : List (BitVec 64)} {out : CallOutcome 64}
    (perform : spec.perform oracle world linMem args = some out) :
    ∃ out', spec.perform oracle world machMem args = some out' ∧
      SyscallView out out' machMem hidden := by
  unfold SyscallSpec.perform at perform ⊢
  split at perform
  · cases perform
  rename_i number rest
  simp only at perform ⊢
  by_cases access : (spec.buffers number.toNat (rest.map (·.toNat))).accessible
    (rest.map (·.toNat)) linMem = true
  rotate_left
  · simp [access] at perform
  simp only [access, ↓reduceIte, Option.some.injEq] at perform
  subst perform
  have bytesIn : ((spec.buffers number.toNat (rest.map (·.toNat))).inputs.flatMap fun buf =>
      machMem.readBytes (buf.addr (rest.map (·.toNat))) buf.len) =
      (spec.buffers number.toNat (rest.map (·.toNat))).inputs.flatMap fun buf =>
        linMem.readBytes (buf.addr (rest.map (·.toNat))) buf.len := by
    refine congrArg List.flatten (List.map_congr_left fun buf hbuf => ?_)
    simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access
    exact view.readBytes (access.1 buf hbuf)
  simp only [view.accessible access, ↓reduceIte, bytesIn]
  refine ⟨_, rfl, rfl, rfl, ?_, by split <;> rfl, fun a hidden' => ?_⟩
  · -- the answer is written at the same buffer on both sides, which Lin sees
    split
    · exact view
    · refine ⟨fun a notHidden => ?_, fun a h => view.readable a (by
        simpa [Memory.readable, Memory.writeBytes] using h), fun a h => view.writable a (by
        simpa [Memory.writable, Memory.writeBytes] using h)⟩
      simp only [Memory.writeBytes]
      split
      · rfl
      · exact view.agree a notHidden
  · split
    · rfl
    · rename_i buf hbuf
      have written : buf ∈ (spec.buffers number.toNat (rest.map (·.toNat))).writes := by
        simp [SyscallBuffers.writes, hbuf]
      simp only [Memory.writeBytes, List.length_take]
      split
      · rename_i inside
        rw [view.buffer_visible access written (a := a) ⟨inside.1, by omega⟩] at hidden'
        cases hidden'
      · rfl

/-! ## The `syscall` instruction -/

/-- The state at a `syscall` instruction holds a modelled system call: its number in `rax` and
its argument words in the argument registers, with every byte defined, and Lin's memory is a view
of the machine's. This is proof-only evidence. -/
structure SyscallReady (state : MachState) (number : Nat) (rest : List (BitVec 64))
    (linMem : Memory) (hidden : Nat → Bool) : Prop where
  /-- the machine models the call with this many arguments -/
  arity : linuxSyscallArity number = some rest.length
  /-- the number is in `rax` -/
  rax : state.regs .rax = some (BitVec.ofNat 64 number)
  /-- the argument words are in the argument registers -/
  args : ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
    state.regs syscallArgRegs[i] = some rest[i]
  /-- every byte is defined -/
  defined : ∀ a, state.undef a = false
  /-- Lin's memory is a view of the machine's -/
  view : MemView linMem state.mem hidden

/-- What a `syscall` leaves: only `rax`, `rcx` and `r11` change among the registers, `rax` holds
Lin's result, Lin's memory after the call is a view of the machine's, the hidden bytes and the
regions are kept, every byte is defined, the events are Lin's, the last of them is the call, and
the process ends exactly when the call is `exit` or `exit_group`. This is proof-only evidence. -/
structure SyscallDone (state final : MachState) (number : Nat) (out : CallOutcome 64)
    (hidden : Nat → Bool) : Prop where
  /-- every register but `rax`, `rcx` and `r11` is kept -/
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → final.regs r = state.regs r
  /-- `rax` holds the result -/
  rax : final.regs .rax = out.results.head?
  /-- Lin's memory after the call is a view of the machine's -/
  view : MemView out.mem final.mem hidden
  /-- the hidden bytes are kept -/
  hiddenKept : ∀ a, hidden a = true → final.mem.bytes a = state.mem.bytes a
  /-- the regions are kept -/
  regions : final.mem.regions = state.mem.regions
  /-- every byte is defined -/
  defined : ∀ a, final.undef a = false
  /-- the events are Lin's -/
  world : final.world = out.world
  /-- the last event is the call -/
  lastEvent : final.world.getLast?.map (·.call.name) = some (.syscall number)
  /-- the process ends exactly at `exit` and `exit_group` -/
  ends : final.exitStatus.isSome = linuxSyscallExits number

/-- A modelled system call's number is below `2^64` and it takes at most three arguments. -/
theorem linuxSyscallArity_lt {number arity : Nat} (h : linuxSyscallArity number = some arity) :
    number < 2 ^ 64 ∧ arity ≤ 3 := by
  unfold linuxSyscallArity at h
  split at h <;> cases h <;> decide

/-- **The `syscall` instruction makes Lin's system call.** From a state ready for a modelled
system call, the machine's step makes the call Lin makes on its view of memory, and leaves what
`SyscallDone` says. -/
theorem syscall_exec (env : MachEnv) (state : MachState) {number : Nat} {rest : List (BitVec 64)}
    {linMem : Memory} {hidden : Nat → Bool} (ready : SyscallReady state number rest linMem hidden)
    {out : CallOutcome 64}
    (perform : env.syscalls.perform env.oracle state.world linMem
      (BitVec.ofNat 64 number :: rest) = some out) (next : BitVec 64) :
    ∃ final, exec env state next (.plain .syscall) = some final ∧ final.rip = next ∧
      SyscallDone state final number out hidden := by
  obtain ⟨out', machPerform, sv⟩ := perform_view ready.view perform
  obtain ⟨small, few⟩ := linuxSyscallArity_lt ready.arity
  have numberNat : (BitVec.ofNat 64 number).toNat = number := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have regs : (syscallArgRegs.take rest.length).mapM state.regs = some rest :=
    mapM_some _ _ _ (by simp [syscallArgRegs]; omega) fun i h h' => by
      simp only [List.getElem_take]
      exact ready.args i h' (by simp [syscallArgRegs] at h ⊢; omega)
  obtain ⟨-, _, _, result, call, hargs, results, world, name⟩ := perform_shape perform
  obtain ⟨rfl, rfl⟩ := List.cons.inj hargs
  simp only [exec, linuxSyscall, ready.rax, numberNat, ready.arity, regs, machPerform,
    sv.results.trans results, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    List.head?_cons]
  have defIn : ∀ (buffers : SyscallBuffers) (args : List Nat), buffers.definedIn args state = true :=
    fun buffers args => by simp [SyscallBuffers.definedIn, MachState.anyUndef, ready.defined]
  simp only [defIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
    exists_eq_left']
  refine ⟨by simp, fun r rax rcx r11 => ?_,
    by simp [MachState.forgetRegs, MachState.setReg, results],
    sv.view, sv.hiddenKept, sv.regions, fun a => ?_, sv.world,
    by simp [sv.world, world, name, numberNat], by cases linuxSyscallExits number <;> simp⟩
  · split <;> simp [MachState.forgetRegs, MachState.setReg, MachState.markBytes, rax, rcx, r11]
  · split <;> simp [MachState.markBytes, MachState.forgetRegs, MachState.setReg, ready.defined]

/-! ## The pattern -/

/-- The moves of the number and the argument words of a system call to their registers. -/
def syscallMoves (srcs : List Src) : List Move :=
  (syscallRegs.zip srcs).map fun (r, src) => { dst := .reg r, src }

/-- What `selectSyscall` gave: a constant number of a modelled system call with as many argument
words as it takes, the code of the moves, and the pattern made of the stores of the kept
registers, the moves, the `syscall`, the copy of the result, the loads of the kept registers and
the store to the destination. This is proof-only evidence. -/
structure SyscallPattern (ctx : SelCtx) (pc : Nat) (srcs : List Src) (dst : Spot) (number : Nat)
    (argCode pat : List Instr) : Prop where
  /-- the number is a constant, and the machine models the call with the other arguments -/
  number : srcs.head? = some (.imm number) ∧ linuxSyscallArity number = some (srcs.length - 1)
  /-- the moves run at once -/
  args : parallelMove .r11 .r11 (syscallMoves srcs) = .ok argCode
  /-- the pattern -/
  shape : pat = (syscallKept ctx pc dst).map (fun r => .store64 (ctx.saveMem r) r) ++ argCode ++
    [.syscall, .movRR .r11 .rax] ++ (syscallKept ctx pc dst).map (fun r => .load64 r (ctx.saveMem r)) ++
    finish dst

theorem selectSyscall_ok {ctx : SelCtx} {pc : Nat} {srcs : List Src} {dst : Spot}
    {pat : List Instr} (h : selectSyscall ctx pc srcs dst = .ok pat) :
    ∃ number argCode, SyscallPattern ctx pc srcs dst number argCode pat := by
  unfold selectSyscall at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · rename_i number hhead
    split at h
    · cases h
    rename_i arity
    have arity' : linuxSyscallArity number = some (srcs.length - 1) := by simpa using arity
    have few := (linuxSyscallArity_lt arity').2
    have filtered : (syscallRegs.zip srcs).filter (fun x => x.fst != .r10) =
        syscallRegs.zip srcs := by
      rcases srcs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
        simp_all [syscallRegs]
    rw [filtered, List.getElem?_eq_none (by cases srcs <;> simp_all <;> omega)] at h
    split at h
    · cases h
    rename_i argCode hcode
    cases h
    exact ⟨number, argCode, ⟨hhead, arity'⟩, hcode, by simp⟩
  · cases h

/-! ## Lin's system call -/

/-- What Lin's step at a system call does: the system call gives an outcome with one result
word, which the destination takes, and the memory and the events are the outcome's. -/
theorem lin_step_syscall {setting : Lin.Setting (Loc Reg) 64} {code : List (Lin.Instr (Loc Reg))}
    {lin lin' : Lin.State (Loc Reg) 64} {args : List (Lin.Operand (Loc Reg))} {dst : Loc Reg}
    (hget : code[lin.pc]? = some (.syscall args dst))
    (h : Lin.step setting code lin = some (.running lin')) :
    ∃ outcome result, setting.syscalls.perform setting.oracle lin.world lin.mem
        (Lin.Operand.evalList lin.vals args) = some outcome ∧ outcome.results = [result] ∧
      lin' = { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst result,
                        mem := outcome.mem, world := outcome.world, calls := lin.calls + 1 } := by
  simp only [Lin.step, hget] at h
  split at h
  · cases h
  rename_i outcome hperform
  obtain ⟨-, _, _, result, _, -, hresult, -⟩ := perform_shape hperform
  rw [hresult] at h
  simp only [Lin.setVals, Option.map_some, Option.some.injEq, Lin.Config.running.injEq] at h
  exact ⟨outcome, result, hperform, hresult, h.symm⟩

/-- **Agreement survives a system call.** After a system call that does not end the process,
the machine agrees with a Lin state that has the call's memory and events, when the locations
live there hold their words. -/
theorem Agrees.of_syscall {ctx : SelCtx} {frameAt : FrameAt} {lin lin' : Lin.State (Loc Reg) 64}
    {mach final : MachState} {number : Nat} {out : CallOutcome 64}
    (agrees : Agrees ctx frameAt lin mach) (done : SyscallDone mach final number out
      (frameAt.hidden ctx.frame))
    (running : final.exitStatus = none) (keepsRegions : out.mem.regions = lin.mem.regions)
    (after : lin'.mem = out.mem ∧ lin'.world = out.world)
    (live : ∀ loc, (ctx.live.liveBefore lin'.pc).contains (locIndex loc) = true →
      final.spotValue (ctx.spot loc) = some (lin'.vals loc)) :
    Agrees ctx frameAt lin' final := by
  have regs : ∀ r ∈ Reg.rbp :: Reg.rsp :: calleeSaved, final.regs r = mach.regs r := by
    intro r hr; apply done.regs <;> rintro rfl <;> simp [calleeSaved] at hr
  have frameTop := agrees.frameTop
  have low := agrees.stackWritable.1
  refine
    { live := live
      rsp := (regs .rsp (by simp)).trans agrees.rsp
      mem := after.1 ▸ done.view
      callerKept := fun a caller outside => by
        rw [done.hiddenKept a (FrameAt.callerHidden_hidden caller outside)]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [done.hiddenKept a (FrameAt.savedArea_hidden inSaved frameTop low)]
        exact agrees.savedKept a inSaved
      world := done.world.trans after.2.symm
      running := running
      frameTop := frameTop
      stackWritable := ⟨low, by simpa [Memory.writable, done.regions] using agrees.stackWritable.2⟩
      noWrap := agrees.noWrap
      defined := done.defined
      regions := done.regions.trans agrees.regions
      aligned := agrees.aligned
      savedDefined := fun r hr => by
        rw [regs r (by rcases List.mem_cons.mp hr with h | h <;> simp [h])]
        exact agrees.savedDefined r hr
      unsavedKept := fun r callee notSaved => by
        rw [regs r (by simp [callee])]
        exact agrees.unsavedKept r callee notSaved
      leaveView := fun a h => agrees.leaveView a (by
        simpa [leaveFrame, Memory.readable, after.1, keepsRegions] using h) }

/-- Two states with the same `rsp`, regions and bytes of a word of the frame, and every byte
defined, load the same word there. -/
theorem load_frame_congr {state state' : MachState} {rsp : BitVec 64} {offset : Nat}
    (held : state.regs .rsp = some rsp) (held' : state'.regs .rsp = some rsp)
    (fits : rsp.toNat + offset < 2 ^ 64) (regions : state'.mem.regions = state.mem.regions)
    (defined : ∀ a, state.undef a = false) (defined' : ∀ a, state'.undef a = false)
    (bytes : ∀ i, i < 8 → state'.mem.bytes (rsp.toNat + offset + i) =
      state.mem.bytes (rsp.toNat + offset + i)) :
    state'.load 8 { base := .rsp, disp := (offset : Int) } =
      state.load 8 { base := .rsp, disp := (offset : Int) } := by
  simp only [MachState.load, MachState.addr_rsp held offset fits,
    MachState.addr_rsp held' offset fits, Option.bind_eq_bind, Option.bind_some]
  rw [MachState.loadAt_congr regions bytes (fun i _ => by rw [defined, defined'])]

/-- Moves to registers do not use the scratch register. -/
theorem movesCode_regs_scratch (scratch scratch' : Reg) :
    ∀ (seq : List Move), (∀ m ∈ seq, ∀ word, m.dst ≠ .mem word) →
      movesCode scratch seq = movesCode scratch' seq
  | [], _ => rfl
  | ⟨dst, src⟩ :: rest, regs => by
    have restEq := movesCode_regs_scratch scratch scratch' rest
      (fun m' hm => regs m' (by simp [hm]))
    simp only [movesCode, List.flatMap_cons] at restEq ⊢
    rw [restEq]
    cases dst with
    | mem word => exact absurd rfl (regs _ (List.mem_cons_self ..) word)
    | reg d => rcases src with (s | s) | imm <;> simp [moveTo]

/-- A register of `saveOrder` is neither `rsp`, a scratch register nor callee-saved. -/
theorem saveOrder_reg {r : Reg} (h : r ∈ saveOrder) :
    r ≠ .rsp ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ∉ calleeSaved := by
  simp only [saveOrder, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## The system call -/

/-- **The pattern of a system call simulates Lin's step.** From a state that agrees with Lin at
a `syscall`, at the start of its pattern, the machine keeps the registers live after the call in
their save slots, places the number and the arguments, and makes the system call. When the call
ends the process the run ends there with Lin's events; otherwise the machine copies the result,
loads the kept registers back and stores the result to the destination, reaching the start of
the next pattern in a state that agrees with Lin's state after the call. -/
theorem syscall_pattern (image : SelImage) (frameAt : FrameAt) (lin lin' : Lin.State (Loc Reg) 64)
    (mach : MachState) (at_ : CallStepAt image frameAt lin lin' mach)
    {args : List (Lin.Operand (Loc Reg))} {dst : Loc Reg}
    (hget : image.fn.code[lin.pc]? = some (.syscall args dst)) :
    ∃ steps mach', CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  have placed := at_.placed
  have selOk := select_ok placed.selected
  have agrees := at_.agrees
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  have fits := frame_fits selOk
  have frameTop : frameAt.rsp.toNat + (Frame.ofFn image.fn).stackBytes = frameAt.top :=
    agrees.frameTop
  have lowLe : frameAt.low ≤ frameAt.rsp.toNat := agrees.stackWritable.1
  have inFrame := agrees.inFrame
  have noWrap : frameAt.rsp.toNat + (Frame.ofFn image.fn).stackBytes < 2 ^ 64 := inFrame.noWrap
  have dataLe := (Frame.ofFn image.fn).dataOffset_le_stackBytes
  -- the pattern, whose number is a constant and whose other operands are the arguments
  obtain ⟨pat, hpat, -, hat, hnextStart⟩ := pattern_at placed.selected hget
  have h : StepAt image.fn image.instrs frameAt lin mach (.syscall args dst) pat :=
    ⟨placed.selected, agrees, hget, hpat, hat, hnextStart⟩
  simp only [selectInstr] at hpat
  obtain ⟨number, argCode, shape⟩ := selectSyscall_ok hpat
  obtain ⟨rest, rfl⟩ : ∃ rest, args = .imm number :: rest := by
    obtain ⟨hhead, -⟩ := shape.number
    rcases args with _ | ⟨_ | n, rest⟩ <;> simp [SelCtx.src] at hhead
    exact ⟨rest, by rw [hhead]⟩
  have arity : linuxSyscallArity number = some rest.length := by simpa using shape.number.2
  obtain ⟨small, few⟩ := linuxSyscallArity_lt arity
  have syscallNot : ∀ r ∈ syscallRegs, r ≠ .rsp ∧ r ≠ .r11 := by decide
  -- Lin's step
  obtain ⟨outcome, result, hperform, hresult, rfl⟩ := lin_step_syscall hget hstep
  have slots := h.saveSlots rfl
  let ctx := SelCtx.ofFn image.fn
  let kept : List Reg := syscallKept ctx lin.pc (ctx.spot dst)
  have inKept : ∀ r ∈ kept, r ∈ saveOrder ∧ mach.regs r = some (lin.vals (.reg r)) ∧
      dst ≠ .reg r := fun r hr => by
    simp only [kept, syscallKept, List.mem_filter] at hr
    exact ⟨hr.1, h.keptHeld rfl (successors_next _ _ _ trivial) hr.2⟩
  have keptNodup : kept.Nodup := List.filter_sublist.nodup (by decide)
  have dstOk : locOk image.fn dst = true := h.defOk (by simp [Backend.defsOf])
  -- the kept registers to their save slots
  obtain ⟨m1, runA, writesA, loadsA⟩ := run_saves slots kept mach (fun r hr => (inKept r hr).1)
    keptNodup inFrame (fun r hr => by rw [(inKept r hr).2.1]; rfl)
  -- the spots the moves of the number and the arguments name
  let srcs : List Src := (Lin.Operand.imm number :: rest).map ctx.src
  let uses : List (Loc Reg) := Backend.usesOf (Lin.Instr.syscall (.imm number :: rest) dst)
  have reads := (liveAt selOk hget).reads
  have usesOk : ∀ l ∈ uses, locOk image.fn l = true := fun l hl => live_locOk selOk (reads l hl)
  let known : List Spot := uses.map ctx.spot
  let regDsts : List Spot := (syscallRegs.take srcs.length).map Spot.reg
  let spots : List Spot := known ++ regDsts ++ [.reg .r11]
  have srcsLen : srcs.length = rest.length + 1 := by simp [srcs]
  have dstRegs : ∀ r ∈ regDsts.flatMap Spot.regs, r ∈ saveOrder := by
    have four : ∀ r ∈ syscallRegs.take 4, r ∈ saveOrder := by decide
    intro r hr
    simp only [regDsts, List.flatMap_map, Spot.regs, List.mem_flatMap, List.mem_singleton] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact four _ ((List.take_sublist_take_left (by omega)).subset hr')
  have regDstsOk : ∀ r, Spot.reg r ∈ regDsts → r ∈ saveOrder := fun r hr =>
    dstRegs r (List.mem_flatMap.mpr ⟨_, hr, List.mem_singleton_self _⟩)
  have apart : SpotsApart .r10 frameAt.rsp spots := by
    refine SpotsApart.frame _ _ (fun r hr => ?_) (fun m hm => ?_)
    · simp only [spots, known, List.mem_append, List.mem_map, List.mem_singleton] at hr
      rcases hr with (⟨l, hl, e⟩ | hr) | e
      · have := (spot_ok image.fn l (usesOk l hl) fits).1 r e; exact ⟨this.1, this.2.2⟩
      · have := saveOrder_reg (regDstsOk r (by simpa [regDsts] using hr)); exact ⟨this.1, this.2.1⟩
      · cases e; decide
    · simp only [spots, known, regDsts, List.mem_append, List.mem_map, List.mem_singleton] at hm
      rcases hm with (⟨l, hl, e⟩ | ⟨r, -, e⟩) | e
      · exact (spot_ok image.fn l (usesOk l hl) fits).2 m e
      all_goals cases e
  -- the words Lin's operands hold
  let store : Spot → BitVec 64 := fun s => (mach.spotValue s).getD 0
  have useHolds : ∀ l ∈ uses, mach.spotValue (ctx.spot l) = some (lin.vals l) :=
    fun l hl => agrees.live l (reads l hl)
  have srcEval : ∀ a ∈ Lin.Operand.imm number :: rest, (ctx.src a).eval store = a.eval lin.vals := by
    intro a ha
    cases a with
    | loc l =>
      simp [SelCtx.src, Src.eval, store, Lin.Operand.eval,
        useHolds l (List.mem_flatMap.mpr ⟨_, ha, by simp [Backend.operandLocs]⟩)]
    | imm value => rfl
  have srcKnown : ∀ src ∈ srcs, ∀ s, src = .loc s → s ∈ known := by
    intro src hsrc s e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsrc
    cases a with
    | loc l =>
      simp only [SelCtx.src, Lin.Operand.loc.injEq] at e; subst e
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, ha, by simp [Backend.operandLocs]⟩)
    | imm _ => cases e
  -- the saves keep every location's spot
  have saveApart : ∀ w ∈ kept.map (saveAddr image.fn frameAt), ∀ n,
      w + 8 ≤ frameAt.rsp.toNat + (Frame.ofFn image.fn).spillOffset n := by
    intro w hw n
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    exact (save_private frameAt slots (inKept r hr).1).2.1 n
  have m1Rsp : m1.regs .rsp = some frameAt.rsp := (writesA.regs .rsp (by simp)).trans agrees.rsp
  have holdsA : ∀ l, locOk image.fn l = true →
      m1.spotValue (ctx.spot l) = mach.spotValue (ctx.spot l) := fun l ok =>
    spotValue_kept inFrame writesA (by simp) ok (by simp)
      (fun n _ w hw => .inr (saveApart w hw n))
  -- the moves of the number and the arguments
  let moves : List Move := syscallMoves srcs
  have moveAt : ∀ m ∈ moves, ∃ k, ∃ h : k < syscallRegs.length, k < srcs.length ∧
      m.dst = .reg syscallRegs[k] ∧ m.src ∈ srcs := by
    intro m hm
    obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hp
    simp only [List.getElem_zip, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [List.length_zip] at hk
    exact ⟨k, by omega, by omega, rfl, List.getElem_mem _⟩
  have movesDsts : moves.map (·.dst) = regDsts := by
    apply List.ext_getElem (by simp [moves, syscallMoves, regDsts, Nat.min_comm])
    intro k h h'
    simp [moves, syscallMoves, regDsts]
  let place : MoveSpots := { temp := .r11, scratch := .r10, rsp := frameAt.rsp, spots, known }
  have okB : ParallelOk place moves :=
    { tempIn := by simp [place, spots]
      distinct := by rw [movesDsts]; exact ((List.take_sublist _ _).map _).nodup (by decide)
      noTemp := fun m hm e => by
        obtain ⟨k, hk, -, e', -⟩ := moveAt m hm
        exact (syscallNot _ (List.getElem_mem hk)).2 (Spot.reg.inj (e'.symm.trans e))
      srcsKnown := fun m hm s e => by
        obtain ⟨k, hk, -, -, hsrc⟩ := moveAt m hm
        exact srcKnown _ hsrc s e }
  obtain ⟨seq, hgo, hcode⟩ := parallelMove_seq shape.args
  obtain ⟨m2, runB, doneB⟩ := parallelMoveGo_runs place moves okB hgo (state := m1) (store := store)
    { apart := apart
      knownIn := fun s hs => by simp [place, spots, hs]
      dstsIn := fun m hm => by
        obtain ⟨k, hk, hk', e', -⟩ := moveAt m hm
        rw [e']
        simp only [place, spots, List.mem_append]
        exact .inl (.inr (List.mem_map_of_mem (List.mem_iff_getElem.mpr
          ⟨k, by simp; omega, by simp [List.getElem_take]⟩)))
      writable := fun m hm word e => by
        obtain ⟨k, hk, -, e', -⟩ := moveAt m hm; rw [e'] at e; cases e
      holds := fun s hs => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
        simp [store, holdsA l (usesOk l hl), useHolds l hl]
      held := m1Rsp
      defined := writesA.defined agrees.defined }
  -- the moves the sequence makes write registers other than `rsp`
  have seqDst : ∀ m ∈ seq, ∃ r, m.dst = .reg r ∧ r ≠ .rsp := by
    obtain ⟨-, dstsSeq, -⟩ := parallelMoveGo_reads (.reg .r11) _ _ seq known hgo
      (fun m hm => okB.srcsKnown m (List.mem_filter.mp hm).1)
    intro m hm
    rcases dstsSeq m hm with h' | h'
    · obtain ⟨m', hm', e'⟩ := List.mem_map.mp h'
      obtain ⟨k, hk, -, e'', -⟩ := moveAt m' (List.mem_filter.mp hm').1
      exact ⟨_, e'.symm.trans e'', (syscallNot _ (List.getElem_mem hk)).1⟩
    · exact ⟨_, h', by decide⟩
  have codeEq : argCode = movesCode .r10 seq := hcode.trans (movesCode_regs_scratch _ _ seq
    fun m hm word e => by obtain ⟨r, e', -⟩ := seqDst m hm; rw [e'] at e; cases e)
  -- what the moves leave
  have m2Regs : ∀ k (h : k < srcs.length) (h' : k < syscallRegs.length),
      m2.regs syscallRegs[k] = some ((srcs[k]).eval store) := by
    intro k h h'
    have hm : moves[k]'(by simp [moves, syscallMoves]; omega) ∈ moves := List.getElem_mem _
    simpa [moves, syscallMoves, MachState.spotValue] using doneB.dsts _ hm
  have writesAB := writesA.trans doneB.writes
  have abRegs : ∀ r ∈ ([] : List Reg) ++ (place.scratch :: place.temp ::
      (moves.map (·.dst)).flatMap Spot.regs), r = .r10 ∨ r = .r11 ∨ r ∈ saveOrder := by
    rw [movesDsts]; intro r hr
    simp only [List.nil_append, List.mem_cons, place] at hr
    rcases hr with rfl | rfl | hr
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (dstRegs r hr))
  -- the state after the moves agrees with Lin on everything but the locations
  have agreesM2 : Agrees ctx frameAt { lin with pc := pastCode image.fn } m2 :=
    agrees.of_writes writesAB
      (fun hr => by
        rcases abRegs _ hr with e | e | e <;> first | exact (saveOrder_reg e).1 rfl | cases e)
      (fun r hr callee => by
        rcases abRegs r hr with rfl | rfl | e
        · simp [calleeSaved] at callee
        · simp [calleeSaved] at callee
        · exact absurd callee (saveOrder_reg e).2.2.2)
      (fun w hw => by
        rw [movesDsts] at hw
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
          exact (save_private frameAt slots (inKept r hr).1).1
        · simp only [regDsts, List.flatMap_map, List.mem_flatMap, Spot.words, List.not_mem_nil,
            and_false, exists_false] at hw)
      rfl rfl (fun loc h => by simp [liveBefore_pastCode] at h)
  -- the saves and the moves in `stepCode`, then on the machine
  let start : Nat := patternStart image.fn lin.pc
  let saves : List Instr := kept.map fun r => .store64 (ctx.saveMem r) r
  let pre : List Instr := saves ++ argCode
  let tail : List Instr := kept.map (fun r => .load64 r (ctx.saveMem r)) ++ finish (ctx.spot dst)
  have patEq : pat = pre ++ Instr.syscall :: Instr.movRR .r11 .rax :: tail := by
    rw [shape.shape]; simp [pre, tail, saves, kept, ctx]
  have preKeeps : ∀ i ∈ pre, i.isStraight = true ∧ i.keepsRsp = true := by
    intro i hi
    simp only [pre, saves, List.mem_append, List.mem_map] at hi
    rcases hi with ⟨r, -, rfl⟩ | hi
    · exact ⟨rfl, rfl⟩
    · rw [codeEq] at hi
      exact ⟨movesCode_straight _ _ i hi, movesCode_keepsRsp _ (by decide) _ (fun m hm r e => by
        obtain ⟨r', e', ne⟩ := seqDst m hm; exact Spot.reg.inj (e'.symm.trans e) ▸ ne) i hi⟩
  have runPre : execStraight pre mach = some m2 := by
    rw [show pre = saves ++ movesCode .r10 seq by simp [pre, codeEq], execStraight_append,
      show execStraight saves mach = some m1 from runA, Option.bind_some, runB]
  have firstSteps : CodeStepsIn image.instrs frameAt.low frameAt.top start mach
      (start + pre.length) m2 :=
    codeSteps_keepsRsp image.instrs (fun i hi => (preKeeps i hi).1) (fun i hi => (preKeeps i hi).2)
      (fun i h => by
        rw [hat i (by rw [patEq]; simp; omega), List.getElem_of_eq patEq,
          List.getElem_append_left h])
      agrees.rspIn runPre
  obtain ⟨first, hfirst, withinFirst⟩ := firstSteps.machine placed.assembled hpatch hpiece
    at_.codeIn agrees.running agreesM2.rspIn
  have machAt : { mach with rip := codeAddr image.placement image.asm start } = mach := by
    rw [show codeAddr image.placement image.asm start = mach.rip from at_.rip.symm]
  rw [machAt] at hfirst withinFirst
  -- the `syscall`
  let index : Nat := start + pre.length
  have hgetSys : image.instrs[index]? = some .syscall := by
    rw [hat pre.length (by rw [patEq]; simp), List.getElem_of_eq patEq]; simp
  let atSys : MachState := { m2 with rip := codeAddr image.placement image.asm index }
  have placedSys := CodeIn.of_kept at_.codeIn (MemKept.of_stepN first hfirst) _ hpiece
  have layout := image.asm.layout_of_holds image.instrs
    (assemble_holds image.instrs image.asm placed.assembled)
  have stepSys : step image.env atSys = exec image.env atSys
      (codeAddr image.placement image.asm (index + 1)) (.plain .syscall) :=
    step_at layout hpatch ⟨placedSys.1, placedSys.2, placedSys.3, placedSys.4⟩ placedSys.4
      agreesM2.running rfl hgetSys (by simp) rfl rfl
  let restWords : List (BitVec 64) := Lin.Operand.evalList lin.vals rest
  have regsEq : syscallRegs = .rax :: syscallArgRegs := rfl
  have ready : SyscallReady atSys number restWords lin.mem (frameAt.hidden ctx.frame) :=
    { arity := by simpa [restWords, Lin.Operand.evalList] using arity
      rax := by
        simpa [srcs, SelCtx.src, Src.eval, syscallRegs] using
          m2Regs 0 (by simp [srcsLen]) (by decide)
      args := fun i h h' => by
        simp only [restWords, Lin.Operand.evalList, List.length_map] at h
        have := m2Regs (i + 1) (by simp [srcsLen]; omega) (by simp [regsEq]; omega)
        simp only [regsEq, List.getElem_cons_succ] at this
        rw [show (atSys.regs syscallArgRegs[i]) = m2.regs syscallArgRegs[i] from rfl, this]
        simp only [srcs, List.getElem_map, List.getElem_cons_succ, restWords,
          Lin.Operand.evalList]
        rw [srcEval _ (List.mem_cons_of_mem _ (List.getElem_mem _))]
      defined := agreesM2.defined
      view := agreesM2.mem }
  obtain ⟨sysState, ranSys, sysRip, done⟩ := syscall_exec image.env atSys ready
    (by rw [show atSys.world = lin.world from agreesM2.world]; exact hperform)
    (codeAddr image.placement image.asm (index + 1))
  have hsecond : stepN image.env (first + 1) mach = some sysState := by
    rw [stepN_add, hfirst]; simp [stepN, atSys, index, stepSys, ranSys]
  have sysRsp : sysState.regs .rsp = some frameAt.rsp :=
    (done.regs .rsp (by decide) (by decide) (by decide)).trans agreesM2.rsp
  have withinTwo : RspWithin image.env mach (first + 1) frameAt.low frameAt.top :=
    withinFirst.append hfirst (RspWithin.upToOne (agreesM2.withRip _).rspIn
      (by simp [stepN, atSys, index, stepSys, ranSys]) (Nat.le_refl 1)
      ⟨frameAt.rsp, sysRsp, lowLe, by omega⟩)
  by_cases ends : linuxSyscallExits number = true
  · -- the call ends the process, with Lin's events
    refine ⟨first + 1, sysState, hsecond, withinTwo, .inr ⟨?_, ?_, ⟨number, done.lastEvent, ends⟩⟩⟩
    · rw [done.ends]; exact ends
    · rw [done.world]; exact List.prefix_refl _
  have running : sysState.exitStatus = none :=
    Option.not_isSome_iff_eq_none.mp (by rw [done.ends]; exact ends)
  have agreesSys : Agrees ctx frameAt
      { lin with pc := pastCode image.fn, mem := outcome.mem, world := outcome.world } sysState :=
    (agreesM2.withRip _).of_syscall done running (perform_shape hperform).1 ⟨rfl, rfl⟩
      (fun loc h => by simp [ctx, liveBefore_pastCode] at h)
  -- the result to `r11`
  let t1 : MachState := { sysState.setReg .r11 result with rip := sysState.rip }
  have runMov : execStraight [.movRR .r11 .rax] sysState = some t1 := by
    simp [execStraight, execPlain, t1, done.rax, hresult]
  have writesMov : Writes [.r11] [] sysState t1 := Writes.setRegRip _ _ _ _
  -- the kept registers back from their save slots, which the moves and the call kept
  have m2Bytes : ∀ a, m2.mem.bytes a = m1.mem.bytes a := fun a =>
    doneB.writes.bytes a fun w hw => by
      rw [movesDsts] at hw
      simp only [regDsts, List.flatMap_map, List.mem_flatMap, Spot.words, List.not_mem_nil,
        and_false, exists_false] at hw
  have t1Rsp : t1.regs .rsp = some frameAt.rsp := (writesMov.regs .rsp (by decide)).trans sysRsp
  have loadsT1 : ∀ r ∈ kept, t1.load 8 (ctx.saveMem r) = some (lin.vals (.reg r)) := by
    intro r hr
    obtain ⟨priv, -, memEq⟩ := save_private frameAt slots (inKept r hr).1
    have privNat : frameAt.rsp.toNat ≤ saveAddr image.fn frameAt r ∧
        saveAddr image.fn frameAt r + 8 ≤ frameAt.rsp.toNat + (Frame.ofFn image.fn).dataOffset :=
      priv
    have addrEq : saveAddr image.fn frameAt r =
        frameAt.rsp.toNat + ctx.frame.saveOffset (saveOrder.idxOf r) := rfl
    rw [memEq, load_frame_congr (offset := ctx.frame.saveOffset (saveOrder.idxOf r)) m1Rsp t1Rsp
      (by omega)
      (by rw [writesMov.regions, done.regions]; exact doneB.writes.regions)
      (writesA.defined agrees.defined) (writesMov.defined done.defined) fun i lt => ?_,
      ← memEq, loadsA r hr, (inKept r hr).2.1]
    have hidden := (FrameAt.private_byte priv (a := saveAddr image.fn frameAt r + i)
      (by omega) (by omega) frameTop lowLe).2.1
    rw [addrEq] at hidden
    rw [writesMov.bytes _ (by simp), done.hiddenKept _ hidden]
    exact m2Bytes _
  obtain ⟨t2, runR, writesR, restored⟩ := run_restores (fn := image.fn) (frameAt := frameAt)
    (fun r => lin.vals (.reg r)) kept t1 (fun r hr => (saveOrder_reg (inKept r hr).1).1)
    keptNodup loadsT1
  -- the result to the destination
  have noRspT : Reg.rsp ∉ [Reg.r11] ++ kept := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨by decide, fun h => (saveOrder_reg (inKept _ h).1).1 rfl⟩
  have r11Held : t2.regs .r11 = some result := by
    rw [writesR.regs .r11 (fun h => (saveOrder_reg (inKept _ h).1).2.2.1 rfl)]
    simp [t1, MachState.setReg]
  obtain ⟨t3, runF, dstHeld, writesF, -⟩ :=
    run_storeLoc (agreesSys.inFrame.writes (writesMov.trans writesR) noRspT) dstOk .r11 .r11 r11Held
  have runTail : execStraight (.movRR .r11 .rax :: tail) sysState = some t3 := by
    rw [show Instr.movRR .r11 .rax :: tail = [.movRR .r11 .rax] ++
        kept.map (fun r => .load64 r (ctx.saveMem r)) ++ finish (ctx.spot dst) by simp [tail],
      execStraight_append, execStraight_append, runMov, Option.bind_some, runR, Option.bind_some]
    exact runF
  -- the tail in `stepCode`, then on the machine
  have tailKeeps : ∀ i ∈ Instr.movRR .r11 .rax :: tail,
      i.isStraight = true ∧ i.keepsRsp = true := by
    intro i hi
    simp only [tail, List.mem_cons, List.mem_append, List.mem_map] at hi
    rcases hi with rfl | ⟨r, hr, rfl⟩ | hi
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, by simp [Instr.keepsRsp, (saveOrder_reg (inKept r hr).1).1]⟩
    · simpa only [Instr.plain, Bool.and_eq_true] using moveTo_plain (scratch := .r11)
        (dst := ctx.spot dst) (.loc (.reg .r11)) (by decide) (spot_not_rsp dstOk) i hi
  have noRspAll : Reg.rsp ∉ [Reg.r11] ++ kept ++ locRegs dst := fun h => by
    rcases List.mem_append.mp h with h | h
    · exact noRspT h
    · cases dst <;> simp [locRegs] at h; exact (locOk_reg dstOk).1 h.symm
  have writesT := (writesMov.trans writesR).trans writesF
  have t3Rsp : t3.regs .rsp = some frameAt.rsp := (writesT.regs .rsp noRspAll).trans sysRsp
  have thirdSteps : CodeStepsIn image.instrs frameAt.low frameAt.top (index + 1) sysState
      (index + 1 + (Instr.movRR .r11 .rax :: tail).length) t3 :=
    codeSteps_keepsRsp image.instrs (fun i hi => (tailKeeps i hi).1)
      (fun i hi => (tailKeeps i hi).2)
      (fun i h => by
        have := hat (pre.length + 1 + i) (by rw [patEq]; simp at h ⊢; omega)
        rw [show start + (pre.length + 1 + i) = index + 1 + i by simp only [index]; omega,
          List.getElem_of_eq patEq] at this
        rw [this]
        simp [List.getElem_append_right, Nat.add_assoc, Nat.add_comm 1 i])
      agreesSys.rspIn runTail
  obtain ⟨third, hthird, withinThird⟩ := thirdSteps.machine placed.assembled hpatch hpiece
    (CodeIn.of_kept at_.codeIn (MemKept.of_stepN _ hsecond)) running
    ⟨frameAt.rsp, t3Rsp, lowLe, by omega⟩
  rw [show { sysState with rip := codeAddr image.placement image.asm (index + 1) } = sysState by
    rw [← sysRip]] at hthird withinThird
  -- the state after the pattern agrees with Lin's after the call
  have succ : lin.pc + 1 ∈ Backend.successors ctx.live.code lin.pc
      (instrIndex (.syscall (.imm number :: rest) dst)) := by
    simp [successors_next _ _ (.syscall (.imm number :: rest) dst) trivial]
  have agreesAfter : Agrees ctx frameAt
      { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst result, mem := outcome.mem,
                 world := outcome.world, calls := lin.calls + 1 } t3 := by
    refine agreesSys.of_writes writesT noRspAll (fun r hr callee => ?_) (fun w hw => ?_) rfl rfl
      (fun loc live => ?_)
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (rfl | hr) | hr
      · simp [calleeSaved] at callee
      · exact absurd callee (saveOrder_reg (inKept r hr).1).2.2.2
      · cases dst with
        | reg d =>
          simp only [locRegs, List.mem_singleton] at hr; subst hr
          exact defsOf_saved hget (by simp [Backend.defsOf]) callee
        | stack _ => simp [locRegs] at hr
    · simp only [List.nil_append] at hw
      exact ((h.writesDst (mach' := t3) (dst := dst) (by simp [Backend.defsOf])).wordOk w hw).1
    · -- the destination holds the result, and any other live location kept its word
      by_cases isDst : loc = dst
      · subst isDst
        simpa [Lin.setVal] using dstHeld
      show t3.spotValue (ctx.spot loc) = some (Lin.setVal lin.vals dst result loc)
      rw [show Lin.setVal lin.vals dst result loc = lin.vals loc by simp [Lin.setVal, isDst]]
      rcases (liveAt selOk hget).after _ succ loc live with isDef | before
      · simp [Backend.defsOf] at isDef; exact absurd isDef isDst
      have okLoc := live_locOk selOk before
      rw [← agrees.live loc before]
      cases loc with
      | reg r =>
        obtain ⟨-, -, notR10, notR11⟩ := locOk_reg okLoc
        show t3.regs r = mach.regs r
        rw [writesF.regs r (by cases dst <;> simp [locRegs] <;> rintro rfl <;> exact isDst rfl)]
        by_cases inK : r ∈ kept
        · rw [restored r inK, (inKept r inK).2.1]
        -- a register not kept is not in `saveOrder`, so neither the moves nor the call write it
        have notSave : r ∉ saveOrder := fun hs => inK (by
          simp only [kept, syscallKept, List.mem_filter, SelCtx.keeps, Bool.and_eq_true,
            Bool.not_eq_true']
          refine ⟨hs, regLiveAfter_of_succ hget succ live, ?_⟩
          cases h' : ((SelCtx.ofFn image.fn).spot dst).isReg r
          · rfl
          · exact absurd ((spot_isReg dst r).mp h').symm isDst)
        rw [writesR.regs r inK, writesMov.regs r (by simpa using notR11),
          done.regs r (fun e => notSave (e ▸ by decide)) (fun e => notSave (e ▸ by decide)) notR11]
        exact writesAB.regs r fun hr => by
          rcases abRegs r hr with rfl | rfl | e
          · exact notR10 rfl
          · exact notR11 rfl
          · exact notSave e
      | stack n =>
        have spillFits : (Frame.ofFn image.fn).spillOffset n + 8 ≤
            (Frame.ofFn image.fn).dataOffset ∧ (Frame.ofFn image.fn).dataOffset ≤
              (Frame.ofFn image.fn).stackBytes := spill_fits image.fn (by simpa [locOk] using okLoc)
        show t3.load 8 ((Frame.ofFn image.fn).spillMem n) =
          mach.load 8 ((Frame.ofFn image.fn).spillMem n)
        refine load_frame_congr agrees.rsp t3Rsp (by omega)
          (by rw [writesT.regions, done.regions, doneB.writes.regions, writesA.regions])
          agrees.defined (writesT.defined done.defined) (fun i lt => ?_)
        -- the slot is hidden, so the call keeps it, and apart from every word the code writes
        have hidden := (FrameAt.private_byte (frame := Frame.ofFn image.fn)
          (w := frameAt.rsp.toNat + (Frame.ofFn image.fn).spillOffset n) ⟨by omega, by omega⟩
          (a := frameAt.rsp.toNat + (Frame.ofFn image.fn).spillOffset n + i) (by omega) (by omega)
          frameTop lowLe).2.1
        rw [writesT.bytes _ (fun w hw => ?_), done.hiddenKept _ hidden]
        · show m2.mem.bytes _ = _
          rw [m2Bytes, writesA.bytes _ (fun w hw => by have := saveApart w hw n; omega)]
        · simp only [List.nil_append, List.append_nil] at hw
          cases dst with
          | reg _ => simp [SelCtx.locWords] at hw
          | stack n' =>
            simp only [SelCtx.locWords, List.mem_singleton] at hw; subst hw
            have ne : n' ≠ n := fun e => isDst (by rw [e])
            show frameAt.rsp.toNat + (Frame.ofFn image.fn).spillOffset n + i <
                frameAt.rsp.toNat + (Frame.ofFn image.fn).spillOffset n' ∨
              frameAt.rsp.toNat + (Frame.ofFn image.fn).spillOffset n' + 8 ≤
                frameAt.rsp.toNat + (Frame.ofFn image.fn).spillOffset n + i
            simp only [Frame.spillOffset]
            omega
  let nextAddr : BitVec 64 :=
    codeAddr image.placement image.asm (index + 1 + (Instr.movRR .r11 .rax :: tail).length)
  refine ⟨first + 1 + third, { t3 with rip := nextAddr },
    by rw [stepN_add, hsecond, Option.bind_some]; exact hthird,
    withinTwo.append hsecond withinThird, .inl ⟨?_, agreesAfter.withRip _⟩⟩
  -- the next pattern starts right after the tail
  show nextAddr = codeAddr image.placement image.asm (patternStart image.fn (lin.pc + 1))
  rw [hnextStart, patEq]
  simp only [nextAddr, index, start, List.length_append, List.length_cons]
  congr 1
  omega

/-- **A call or a system call simulates Lin's step on the machine.** From a machine state that
agrees with a Lin state at a call or a system call, at the address of its pattern, the machine
steps to the address of the next pattern in a state that agrees with Lin's state after the call,
or ends the process at an `exit` whose events begin Lin's. -/
theorem select_call (image : SelImage) (frameAt : FrameAt) (lin lin' : Lin.State (Loc Reg) 64)
    (mach : MachState) (at_ : CallStepAt image frameAt lin lin' mach)
    (kind : (image.fn.code[lin.pc]?).any (fun instr => instr matches .call .. | .syscall ..) =
      true) :
    ∃ steps mach', CallStepDone image frameAt lin' mach steps mach' := by
  cases hget : image.fn.code[lin.pc]? with
  | none => simp [hget] at kind
  | some instr =>
    rw [hget] at kind
    cases instr <;> simp at kind
    case call sym args dsts => exact call_pattern image frameAt lin lin' mach at_ hget
    case syscall args dst => exact syscall_pattern image frameAt lin lin' mach at_ hget

end Millipede.X64
