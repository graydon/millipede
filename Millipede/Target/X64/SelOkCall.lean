module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's calls and returns for generic selection

`ret_step`, `call_step` and `ccall_step` prove the fields of `SelTarget.Patterns` of the same
names for x86-64, each one machine step at an assembled instruction. A `ret` asks for no
relocation, so `step_at` runs it. A `call` does, and `callAt_step` reads it with `X64.call_step`:
the machine calls the C function whose entry is at the symbol's address, or pushes the return
address and jumps there. `ccall_step` reads the arguments with `callC_args` and
Lin's view of the buffers with `view_buffers`.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (codeAddr)
open MachState (stored loadAt_stored_same8)

/-- **A return pops the return address into `rip`.** The `ret` asks for no relocation, so the
machine fetches and executes it as `step_at` says; its pop reads the word at `rsp`. -/
theorem ret_step (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (retAddr sp : BitVec 64) :
    target.Placed env placement instrs asm state.mem → instrs[i]? = some .ret →
    state.rip = codeAddr placement asm i → state.exitStatus = none →
    state.load 8 (rspMem 0) = some retAddr → state.regs .rsp = some sp →
    ∃ next, step env state = some next ∧ next.rip = retAddr ∧
      next.regs .rsp = some (sp + BitVec.ofNat 64 8) ∧
      (∀ r, r ≠ .rsp → next.regs r = state.regs r) ∧ next.mem = state.mem ∧
      next.undef = state.undef ∧ next.world = state.world ∧ next.exitStatus = none := by
  intro placed hget hrip hrun hret hsp
  rw [step_at placed hrun hrip hget (by simp) rfl rfl]
  simp [MachState.load, MachState.addr, rspMem, hsp] at hret
  cases hload : state.loadAt 8 sp.toNat <;> simp only [hload, Option.bind_none, Option.bind_some,
    reduceCtorEq] at hret
  simp [exec, execPlain, MachState.pop, hsp, hload, hret, MachState.setReg, hrun]
  grind

/-- A `call` at the state's instruction of a placed function, of a symbol placed at `addr`. This
is proof-only evidence. -/
structure CallAt (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (sym : String) (addr : Nat) : Prop where
  /-- the function is placed -/
  placed : target.Placed env placement instrs asm state.mem
  /-- its instruction `i` is a call of the symbol -/
  get : instrs[i]? = some (.call sym)
  /-- the state is at that instruction -/
  rip : state.rip = codeAddr placement asm i
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the symbol is placed at `addr` -/
  symbol : placement.symbolAddr sym = some addr

/-- **The machine runs a patched `call` as a call of its symbol's address.** It calls the C
function whose entry is there, or pushes the return address and jumps there. The proof reads the
patched field of the call's relocation, which no other relocation's field overlaps. -/
theorem callAt_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i : Nat} {sym : String} {addr : Nat}
    (call : CallAt env placement instrs asm state i sym addr) :
    step env state = match cEntryAt env addr with
      | some entry => callC env state entry (codeAddr placement asm (i + 1))
      | none => (state.push (codeAddr placement asm (i + 1))).map
          ({ · with rip := BitVec.ofNat 64 addr }) := by
  obtain ⟨bytes, code⟩ := assembledAt call.placed
  rw [X64.call_step code.assembled code.patched code.placed call.get call.symbol call.running call.rip]
  simp only [exec, call.rip, codeAddr, callRel_target, cEntryAt]
  cases List.find? (fun x => x.addr == (BitVec.ofNat 64 addr).toNat) env.cEntries
  · cases state.push _ <;> rfl
  · rfl

/-- **A call of code pushes the return address and enters the symbol's address.** -/
theorem call_step (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (sym : String) (addr : Nat) (sp : BitVec 64) :
    target.Placed env placement instrs asm state.mem → instrs[i]? = some (.call sym) →
    state.rip = codeAddr placement asm i → state.exitStatus = none →
    placement.symbolAddr sym = some addr → target.cCall env addr = none →
    state.regs .rsp = some sp → sp.toNat % 16 = 0 → 8 ≤ sp.toNat →
    state.mem.writable (sp.toNat - 8) 8 = true → (∀ a, state.undef a = false) →
    ∃ next, step env state = some next ∧ next.rip = BitVec.ofNat 64 addr ∧
      next.regs .rsp = some (sp - BitVec.ofNat 64 8) ∧
      next.load 8 (rspMem 0) = some (codeAddr placement asm (i + 1)) ∧
      (∀ r, r ∈ argRegs ∨ r ∈ Reg.rbp :: calleeSaved → next.regs r = state.regs r) ∧
      (∀ a, inRange (sp.toNat - 8) 8 a = false → next.mem.bytes a = state.mem.bytes a) ∧
      next.mem.regions = state.mem.regions ∧ (∀ a, next.undef a = false) ∧
      next.world = state.world ∧ next.exitStatus = none := by
  intro placed hget hrip hrun hsym hc hsp _ room writable defined
  have stepped := callAt_step ⟨placed, hget, hrip, hrun, hsym⟩
  rw [← toNat_sub_eight room] at writable
  rw [show cEntryAt env addr = none by simpa [target] using hc, push_eq _ hsp writable] at stepped
  have held : (stored (state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat
      (codeAddr placement asm (i + 1))).regs .rsp = some (sp - 8) := by
    simp [stored, MachState.markBytes, MachState.setReg]
  refine ⟨_, stepped, rfl, held, ?_, fun r hr => ?_, fun a ha => ?_, rfl, fun a => ?_, rfl, hrun⟩
  · -- the return address is the word at the new `rsp`
    change MachState.load (stored (state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat
      (codeAddr placement asm (i + 1))) 8 (slotMem 0) = _
    simp only [MachState.load, addr_rsp held (offset := 0) (by omega), Nat.add_zero,
      Option.bind_eq_bind, Option.bind_some]
    rw [loadAt_stored_same8 (state.setReg .rsp (sp - 8)) (addr := (sp - 8).toNat) _ writable]; rfl
  · have : r ≠ .rsp := (by decide : ∀ r ∈ argRegs ++ Reg.rbp :: calleeSaved, r ≠ .rsp) r
      (List.mem_append.mpr hr)
    simp [stored, MachState.markBytes, MachState.setReg, this]
  · simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
    exact SelTarget.writeNat_bytes_apart _ _ (by simp; omega)
  · simp [stored, MachState.markBytes, MachState.setReg, defined]

/-! ## A call of C -/

/-- Writing the answer of a call of C keeps the regions and every byte outside its buffers, and
writes a byte alike on two memories that hold it alike. -/
theorem writeBuffers_bytes (args : List Nat) (a : Nat) (bufs : List Buffer) :
    ∀ (mem mem' : Memory) (out : List UInt8),
      (mem.writeBuffers args bufs out).regions = mem.regions ∧
      ((∀ buf ∈ bufs, ¬ (buf.addr args ≤ a ∧ a < buf.addr args + buf.len)) →
        (mem.writeBuffers args bufs out).bytes a = mem.bytes a) ∧
      (mem.bytes a = mem'.bytes a →
        (mem.writeBuffers args bufs out).bytes a = (mem'.writeBuffers args bufs out).bytes a) := by
  induction bufs with
  | nil => simp [Memory.writeBuffers]
  | cons buf bufs ih =>
    intro mem mem' out
    obtain ⟨regions, outside, congr⟩ := ih (mem.writeBytes (buf.addr args) (out.take buf.len))
      (mem'.writeBytes (buf.addr args) (out.take buf.len)) (out.drop buf.len)
    simp only [Memory.writeBuffers, List.mem_cons, forall_eq_or_imp]
    refine ⟨regions, fun ⟨here, rest⟩ => (outside rest).trans ?_, fun same => congr ?_⟩ <;>
      simp only [Memory.writeBytes, List.length_take] <;> split <;> first | rfl | omega | exact same

/-- Writing the answer on the machine writes it on the machine's memory and leaves every defined
byte defined. -/
theorem writeBuffers_eq (args : List Nat) :
    ∀ (bufs : List Buffer) (state : MachState) (out : List UInt8), ∃ undef : Nat → Bool,
      state.writeBuffers args bufs out =
        { state with mem := state.mem.writeBuffers args bufs out, undef } ∧
      ((∀ a, state.undef a = false) → ∀ a, undef a = false)
  | [], state, _ => ⟨state.undef, rfl, fun h => h⟩
  | buf :: bufs, state, out => by
    obtain ⟨undef, eq, defined⟩ := writeBuffers_eq args bufs
      { state.markBytes (buf.addr args) buf.len false with
        mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) } (out.drop buf.len)
    refine ⟨undef, by simp only [MachState.writeBuffers]; rw [eq]; rfl, fun h => defined ?_⟩
    intro a
    simp only [MachState.markBytes]
    split <;> simp [h]

/-- The buffers of a call accessible in Lin's view of memory are accessible on the machine, and
its input buffers hold the machine's bytes. -/
theorem view_buffers {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {buffers : SyscallBuffers} {args : List Nat}
    (access : buffers.accessible args linMem = true) :
    buffers.accessible args machMem = true ∧
      (buffers.inputs.flatMap fun buf => machMem.readBytes (buf.addr args) buf.len) =
        buffers.inputs.flatMap fun buf => linMem.readBytes (buf.addr args) buf.len := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access ⊢
  refine ⟨⟨fun buf hbuf => SelTarget.readable_iff.mpr fun i lt => (view.readable _
      (SelTarget.readable_iff.mp (access.1 buf hbuf) i lt)).1, fun buf hbuf =>
    SelTarget.writable_iff.mpr fun i lt => view.writable _
      (SelTarget.writable_iff.mp (access.2 buf hbuf) i lt)⟩,
    congrArg List.flatten (List.map_congr_left fun buf hbuf => ?_)⟩
  simp only [Memory.readBytes]
  exact List.map_congr_left fun i hi => view.agree _ (view.readable _
    (SelTarget.readable_iff.mp (access.1 buf hbuf) i (by simpa using hi))).2

/-- The machine's `callC` reads the argument words that `ArgsAt` places. -/
theorem callC_args {state : MachState} {sp : BitVec 64} {args : List (BitVec 64)}
    (argsAt : target.ArgsAt state sp args) :
    (cArgRegs.take args.length).mapM state.regs = some (args.take argRegs.length) ∧
      (List.range (args.length - cArgRegs.length)).mapM (fun i =>
          (state.loadAt 8 (sp + BitVec.ofNat 64 (8 * i)).toNat).bind fun word => word) =
        some (args.drop argRegs.length) := by
  have regArgs : ∀ i (h : i < argRegs.length) (h' : i < args.length),
    state.regs argRegs[i] = some args[i] := argsAt.regArgs
  have stackArgs : ∀ i (h : i < args.length), argRegs.length ≤ i →
      target.load8 state (sp + BitVec.ofNat 64 (8 * (i - argRegs.length))).toNat = some args[i] :=
    argsAt.stackArgs
  refine ⟨mapM_some_iff.mpr ⟨by simp [cArgRegs, argRegs, Nat.min_comm], fun i h h' => ?_⟩,
    mapM_some_iff.mpr ⟨by simp [cArgRegs, argRegs], fun i h h' => ?_⟩⟩
  · simp only [List.getElem_take]
    exact regArgs i (by simp [cArgRegs] at h; simp [argRegs]; omega) (by simp at h'; omega)
  · simp only [List.getElem_range, List.getElem_drop]
    have load := stackArgs (argRegs.length + i) (by simp at h'; omega) (by omega)
    rw [show argRegs.length + i - argRegs.length = i by omega] at load
    rw [← load]
    simp only [MachState.loadAt, SelTarget.load8, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc, Option.bind_some]
    rfl

/-- **A call of C makes the call in one step, returning as its meaning says.** The machine's
`callC` reads the arguments where `ArgsAt` puts them and the input buffers as Lin sees them, and
writes the answer over the buffers; a byte Lin hides is not in a buffer Lin may write. -/
theorem ccall_step (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (sym : String) (addr : Nat) (sp : BitVec 64)
    (meaning : World → List (BitVec 64) → Memory → Option (CallOutcome 64))
    (args : List (BitVec 64)) (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome 64) :
    target.Placed env placement instrs asm state.mem → instrs[i]? = some (.call sym) →
    state.rip = codeAddr placement asm i → state.exitStatus = none →
    placement.symbolAddr sym = some addr → target.cCall env addr = some meaning →
    state.regs .rsp = some sp → sp.toNat % 16 = 0 → 8 ≤ sp.toNat →
    state.mem.writable (sp.toNat - 8) 8 = true → (∀ a, state.undef a = false) →
    (∀ r ∈ Reg.rbp :: calleeSaved, (state.regs r).isSome) → target.ArgsAt state sp args →
    MemView linMem state.mem (fun a => hidden a || inRange (sp.toNat - 8) 8 a) →
    meaning state.world args linMem = some outcome →
    ∃ next, step env state = some next ∧
      target.ExitOk state (sp - BitVec.ofNat 64 8) (codeAddr placement asm (i + 1)) 8 hidden
        outcome next := by
  intro placed hget hrip hrun hsym hc hsp aligned room writable defined _ argsAt view hmeaning
  obtain ⟨entry, hentry, rfl⟩ : ∃ entry, cEntryAt env addr = some entry ∧
      cCallMeaning env.oracle entry = meaning := by simpa [target] using hc
  rw [callAt_step ⟨placed, hget, hrip, hrun, hsym⟩, hentry]
  simp only [cCallMeaning] at hmeaning
  split at hmeaning <;> simp only [Option.some.injEq, reduceCtorEq] at hmeaning
  rename_i ok; obtain ⟨count, access⟩ := ok; subst hmeaning
  obtain ⟨regs, stack⟩ := callC_args argsAt
  have hsub := toNat_sub_eight room
  rw [← hsub] at writable
  simp only [callC, hsp, ← count, regs, stack, push_eq _ hsp writable, Option.bind_eq_bind,
    Option.bind_some, List.take_append_drop]
  -- the machine's checks pass, and it reads the bytes Lin reads
  obtain ⟨machAccess, inputs⟩ := view_buffers view access
  simp only [show (sp.toNat % 16 != 0) = false by simp [aligned], machAccess, inputs,
    show ∀ words, (entry.buffers words).definedIn words state = true by
      simp [SyscallBuffers.definedIn, MachState.anyUndef, defined],
    Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  -- name the words, the buffers, the extern call's outcome and the state after the push
  generalize args.map (·.toNat) = words at *
  generalize entry.buffers words = buffers at *
  generalize World.callExtern env.oracle state.world _ = extern
  let pushed : MachState :=
    stored (state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat (codeAddr placement asm (i + 1))
  obtain ⟨undef, written, writtenDefined⟩ :=
    writeBuffers_eq words buffers.writes pushed extern.answer.bytesOut
  rw [written]
  let answered : Memory := pushed.mem.writeBuffers words buffers.writes extern.answer.bytesOut
  have linRegions := (writeBuffers_bytes words 0 buffers.writes linMem linMem
    extern.answer.bytesOut).1
  have regions : answered.regions = state.mem.regions :=
    (writeBuffers_bytes words 0 buffers.writes pushed.mem linMem extern.answer.bytesOut).1
  have regsEq : ∀ s : MachState, target.regs s = s.regs := fun _ => rfl
  -- the three ways the result returns, each a state as `ExitOk` asks
  by_cases hres : entry.hiddenResult = true <;> by_cases two : entry.resultWords = 2 <;>
    simp only [hres, two, ite_true, ite_false, Bool.false_eq_true] <;> refine ⟨_, rfl, ?_⟩
  all_goals
    refine { pc := rfl, running := hrun, spKept := ?_, kept := fun r hr => ?_
             results := fun j h h' => ?_, world := rfl, mem := fun a outside => ?_
             regions := regions, defined := fun a => writtenDefined (fun a => by
               simp [pushed, stored, MachState.markBytes, MachState.setReg, defined]) a
             readable := fun a h => ?_, writable := fun a h => ?_ }
    · simp [regsEq, show target.sp = .rsp from rfl, show target.retBytes = 8 from rfl,
        MachState.setReg, BitVec.sub_add_cancel]
    · -- `rbp` and the callee-saved registers are neither caller-saved nor results
      have := (by decide : ∀ r ∈ Reg.rbp :: calleeSaved,
        r ∉ callerSavedRegs ∧ r ≠ .rsp ∧ r ≠ .rax ∧ r ≠ .rdx) r hr
      simp [regsEq, pushed, stored, MachState.markBytes, MachState.setReg, MachState.forgetRegs,
        this]
    · -- the result words are in `rax` and `rdx`
      rcases j with _ | _ | j
      · rw [regsEq, show target.kit.conv.results[0]'h' = Reg.rax from rfl]
        simp_all [cResults, MachState.setReg]
      · rw [regsEq, show target.kit.conv.results[1]'h' = Reg.rdx from rfl]
        simp only [cResults] at h ⊢
        split at h <;> (try split at h) <;> simp_all [MachState.setReg] <;> omega
      · exact absurd h' (Nat.not_lt.mpr (Nat.le_add_left 2 j))
    · -- a byte outside the return address is the outcome's, or as at entry when hidden
      change inRange ((sp - 8).toNat + 8 - 8) 8 a = false at outside
      simp only [hsub, inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at outside
      have kept : pushed.mem.bytes a = state.mem.bytes a :=
        SelTarget.writeNat_bytes_apart _ _ (by simp; omega)
      change answered.bytes a = _
      cases hh : hidden a
      · exact (writeBuffers_bytes words a buffers.writes _ linMem _).2.2
          (kept.trans (view.agree a (by simp [hh, inRange]; omega)))
      · exact ((writeBuffers_bytes words a buffers.writes _ linMem _).2.1 fun buf hbuf inside => by
          have := SelTarget.MemView.visibleOfWritable view (SyscallBuffers.writes_writable access buf hbuf)
            inside.1 inside.2
          simp [hh] at this).trans kept
    · rw [Memory.readable, linRegions] at h
      obtain ⟨readable, visible⟩ := view.readable a h
      simp only [Bool.or_eq_false_iff] at visible
      exact ⟨show answered.readable a 1 = true by simpa [Memory.readable, regions] using readable,
        visible.1⟩
    · rw [Memory.writable, linRegions] at h
      change answered.writable a 1 = true
      simpa [Memory.writable, regions] using view.writable a h

end Millipede.X64.Sel
