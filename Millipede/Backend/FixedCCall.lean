module

public import Millipede.Backend.SelSyscall
public import Millipede.Compile.CCall

/-!
# A call of C on a machine that keeps no return address on the stack

A fixed-width machine calls a C function in one step that asks `cCallMeaning` of the entry on the
machine's memory, and whatever differs between targets is where the arguments and the results
sit. These are the facts about that meaning which the selection proof of every such target needs.

`cCallMeaning_view` shows that when Lin's memory is a view of the machine's, the call that Lin's
memory lets through is let through by the machine's, and its answer is the same where Lin sees it.
`ExitOk.of_cCall` turns it into the state a call returns in, for a target whose registers the call
sets as `ExitOk` asks, and `MemKept.of_cCallMeaning` shows that the call keeps the code.
-/

namespace Millipede.Backend

namespace SelTarget

/-- How a machine C call's outcome matches the Lin call's outcome through a `MemView`. This is
proof-only evidence. -/
public structure CCallViewOutcome {wordBits : Nat} (machMem : Memory) (hidden : Nat → Bool)
    (outcome machOut : CallOutcome wordBits) : Prop where
  /-- the machine call returns the same result words as the Lin call -/
  sameResults : machOut.results = outcome.results
  /-- the machine call leaves the same world as the Lin call -/
  sameWorld : machOut.world = outcome.world
  /-- the machine call keeps memory regions unchanged -/
  regions : machOut.mem.regions = machMem.regions
  /-- visible bytes agree with the Lin outcome -/
  visible : ∀ a, hidden a = false → machOut.mem.bytes a = outcome.mem.bytes a
  /-- hidden bytes remain as they were in machine memory -/
  hiddenBytes : ∀ a, hidden a = true → machOut.mem.bytes a = machMem.bytes a
  /-- every byte readable in the Lin outcome is readable and visible in the machine outcome -/
  readable :
    ∀ a, outcome.mem.readable a 1 = true → machOut.mem.readable a 1 = true ∧ hidden a = false
  /-- every byte writable in the Lin outcome is writable in the machine outcome -/
  writable : ∀ a, outcome.mem.writable a 1 = true → machOut.mem.writable a 1 = true

/-- When Lin's memory is a view of the machine's, a C call accepted on Lin's memory is accepted on
the machine's memory and matches its results, world, and visible bytes while preserving hidden
bytes. -/
-- readability-allow: binders (public SelTarget API called by Target/A64/SelLaws and Target/RV/SelLaws)
public theorem cCallMeaning_view {wordBits : Nat} {oracle : Oracle} {entry : CEntry} {world : World}
    {args : List (BitVec wordBits)} {linMem machMem : Memory} {hidden : Nat → Bool}
    {outcome : CallOutcome wordBits} (view : MemView linMem machMem hidden)
    (called : cCallMeaning oracle entry world args linMem = some outcome) :
    ∃ machOut,
      cCallMeaning oracle entry world args machMem = some machOut ∧
        CCallViewOutcome machMem hidden outcome machOut := by
  unfold cCallMeaning at called ⊢
  simp only at called ⊢
  split at called
  · rename_i ok
    obtain ⟨count, access⟩ := ok
    simp only [Option.some.injEq] at called
    subst called
    obtain ⟨machAccess, inputs⟩ := view_buffers view access
    simp only [count, machAccess, inputs, and_self, ↓reduceIte]
    generalize World.callExtern oracle world _ = extern
    generalize args.map (·.toNat) = words at *
    generalize entry.buffers words = buffers at *
    have linRegions :=
      (writeBuffers_bytes words 0 buffers.writes linMem linMem extern.answer.bytesOut).1
    have regions :=
      (writeBuffers_bytes words 0 buffers.writes machMem linMem extern.answer.bytesOut).1
    refine ⟨_, rfl, ?_⟩
    exact
      { sameResults := rfl
        sameWorld := rfl
        regions
        visible := fun a nh =>
          (writeBuffers_bytes words a buffers.writes machMem linMem _).2.2 (view.agree a nh)
        hiddenBytes := fun a ih =>
          (writeBuffers_bytes words a buffers.writes machMem linMem _).2.1 fun buf hb ins => by
            have hVis :=
              MemView.visibleOfWritable view (SyscallBuffers.writes_writable access buf hb) ins.1
                ins.2
            simp [ih] at hVis
        readable := fun a h => by
          rw [Memory.readable, linRegions] at h
          obtain ⟨r, v⟩ := view.readable a h
          exact ⟨by simpa [Memory.readable, regions] using r, v⟩
        writable := fun a h => by
          rw [Memory.writable, linRegions] at h
          simpa [Memory.writable, regions] using view.writable a h }
  · cases called

/-- A C call writes only buffers that may be written, so it keeps the regions and every byte that
may not be written. -/
-- readability-allow: binders (public SelTarget API called by Target/RV/SelLaws)
public theorem MemKept.of_cCallMeaning {wordBits : Nat} {oracle : Oracle} {entry : CEntry}
    {world : World} {args : List (BitVec wordBits)} {mem : Memory} {outcome : CallOutcome wordBits}
    (called : cCallMeaning oracle entry world args mem = some outcome) :
    MemKept mem outcome.mem := by
  unfold cCallMeaning at called
  simp only at called
  split at called
  · rename_i ok
    simp only [Option.some.injEq] at called
    subst called
    refine ⟨(writeBuffers_bytes _ 0 _ mem mem _).1, fun a notWritable => ?_⟩
    refine
      (writeBuffers_bytes _ a _ mem mem _).2.1 fun buf hbuf inside => by
        have hWrite :=
          writable_iff.mp (SyscallBuffers.writes_writable ok.2 buf hbuf)
            (a - buf.addr (args.map (·.toNat))) (by omega)
        have hAddr : buf.addr (args.map (·.toNat)) + (a - buf.addr (args.map (·.toNat))) = a := by
          omega
        rw [hAddr] at hWrite
        simp [hWrite] at notWritable
  · cases called

/-- Data identifying a single C call transition on target `t`. This is data. -/
private structure CCallExitInput (t : SelTarget) where
  /-- the oracle answering extern calls -/
  oracle : Oracle
  /-- the C entry being called -/
  entry : CEntry
  /-- the machine state at the call site -/
  state : t.State
  /-- the machine state upon return -/
  final : t.State
  /-- the stack pointer at the call site -/
  sp : BitVec t.wordBits
  /-- the return address -/
  retAddr : BitVec t.wordBits
  /-- the argument words passed to the call -/
  args : List (BitVec t.wordBits)
  /-- Lin's memory view before the call -/
  linMem : Memory
  /-- addresses hidden from Lin -/
  hidden : Nat → Bool
  /-- the Lin call outcome -/
  outcome : CallOutcome t.wordBits
  /-- the machine call outcome -/
  machOut : CallOutcome t.wordBits
  /-- the result words exposed to the caller -/
  res : List (BitVec t.wordBits)

/-- Evidence that `input.final` is a valid return state from `input.state` for a C call on a target
with `t.retBytes = 0`. This is proof-only evidence. -/
private structure CCallExitFacts (t : SelTarget) (input : CCallExitInput t) : Prop where
  /-- Lin's memory is a view of the machine's memory outside hidden and return-address bytes -/
  view :
    MemView input.linMem (t.mem input.state)
      (fun a => input.hidden a || inRange (input.sp.toNat - t.retBytes) t.retBytes a)
  /-- the call succeeds on Lin's memory with `input.outcome` -/
  called :
    cCallMeaning input.oracle input.entry (t.world input.state) input.args input.linMem =
      some input.outcome
  /-- the call succeeds on machine memory with `input.machOut` -/
  machine :
    cCallMeaning input.oracle input.entry (t.world input.state) input.args (t.mem input.state) =
      some input.machOut
  /-- the final program counter is the return address -/
  pc : t.pc input.final = input.retAddr
  /-- the machine has not exited -/
  running : t.exitStatus input.final = none
  /-- the stack pointer is preserved -/
  spKept : t.regs input.final t.sp = some input.sp
  /-- callee-saved registers are preserved -/
  kept : ∀ r ∈ t.keptRegs, t.regs input.final r = t.regs input.state r
  /-- result registers hold `input.res` once machine results match Lin results -/
  resOk :
    input.machOut.results = input.outcome.results →
      ∀ i (h : i < input.res.length) (h' : i < t.kit.conv.results.length),
        t.regs input.final t.kit.conv.results[i] = some input.res[i]
  /-- the final world is the machine outcome's world -/
  world : t.world input.final = input.machOut.world
  /-- the final memory is the machine outcome's memory -/
  mem : t.mem input.final = input.machOut.mem
  /-- no memory byte is marked undefined in `input.final` -/
  defined : ∀ a, t.undef input.final a = false

/-- Builds `ExitOk` for a C call on a target whose call pushes no return address onto the stack. -/
private theorem ExitOk.of_cCall_core (t : SelTarget) (noRet : t.retBytes = 0)
    (input : CCallExitInput t) (facts : CCallExitFacts t input) :
    t.ExitOk input.state (input.sp - BitVec.ofNat t.wordBits t.retBytes) input.retAddr t.retBytes
      input.hidden { input.outcome with results := input.res } input.final := by
  have noStack : ∀ low a, inRange low t.retBytes a = false := by simp [inRange, noRet]
  have view := facts.view
  simp only [noStack, Bool.or_false] at view
  obtain ⟨machOut', machine', viewOut⟩ := cCallMeaning_view view facts.called
  obtain rfl : machOut' = input.machOut := Option.some.inj (machine'.symm.trans facts.machine)
  refine
    { pc := facts.pc
      running := facts.running
      spKept := by
        rw [facts.spKept]
        simp [noRet]
      kept := facts.kept
      results := facts.resOk viewOut.sameResults
      world := facts.world.trans viewOut.sameWorld
      regions := by rw [facts.mem, viewOut.regions]
      defined := facts.defined
      mem := fun a _ => by
        rw [facts.mem]
        cases h : input.hidden a <;>
          first
          | simpa using viewOut.visible a h
          | simpa using viewOut.hiddenBytes a h
      readable := fun a h => by
        obtain ⟨mr, nh⟩ := viewOut.readable a h
        exact ⟨by simpa [Memory.readable, facts.mem] using mr, nh⟩
      writable := fun a h => by simpa [Memory.writable, facts.mem] using viewOut.writable a h }

/-- On a target whose call takes no stack bytes for its return address, a return state matching
the machine C call satisfies `ExitOk` for the Lin call outcome on its memory view. -/
-- readability-allow: binders (public SelTarget API called by Target/A64/SelLaws and Target/RV/SelLaws)
public theorem ExitOk.of_cCall (t : SelTarget) (noRet : t.retBytes = 0) {oracle : Oracle}
    {entry : CEntry} {state final : t.State} {sp retAddr : BitVec t.wordBits}
    {args : List (BitVec t.wordBits)} {linMem : Memory} {hidden : Nat → Bool}
    {outcome machOut : CallOutcome t.wordBits}
    (view :
      MemView linMem (t.mem state)
        (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a))
    (called : cCallMeaning oracle entry (t.world state) args linMem = some outcome)
    (machine : cCallMeaning oracle entry (t.world state) args (t.mem state) = some machOut)
    (pc : t.pc final = retAddr) (running : t.exitStatus final = none)
    (spKept : t.regs final t.sp = some sp)
    (kept : ∀ r ∈ t.keptRegs, t.regs final r = t.regs state r)
    (results :
      ∀ i (h : i < machOut.results.length) (h' : i < t.kit.conv.results.length),
        t.regs final t.kit.conv.results[i] = some machOut.results[i])
    (world : t.world final = machOut.world) (mem : t.mem final = machOut.mem)
    (defined : ∀ a, t.undef final a = false) :
    t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes) retAddr t.retBytes hidden outcome
      final := by
  let input : CCallExitInput t :=
    { oracle, entry, state, final, sp, retAddr, args, linMem, hidden, outcome, machOut,
      res := outcome.results }
  have facts : CCallExitFacts t input :=
    { view, called, machine, pc, running, spKept, kept, world, mem, defined
      resOk := fun same i h h' => by
        change machOut.results = outcome.results at same
        have hLen : i < machOut.results.length := by
          rw [same]
          exact h
        have hElem : machOut.results[i] = outcome.results[i] := by simp [same]
        exact (results i hLen h').trans (congrArg some hElem) }
  exact ExitOk.of_cCall_core t noRet input facts

/-- On a target whose call takes no stack bytes for its return address, a return state for a
hidden-result C call satisfies `ExitOk` with no result words read from registers. -/
-- readability-allow: binders (public SelTarget API called by Target/A64/SelLaws and Target/RV/SelLaws)
public theorem ExitOk.of_cCallHidden (t : SelTarget) (noRet : t.retBytes = 0) {oracle : Oracle}
    {entry : CEntry} {state final : t.State} {sp retAddr : BitVec t.wordBits}
    {args : List (BitVec t.wordBits)} {linMem : Memory} {hidden : Nat → Bool}
    {outcome machOut : CallOutcome t.wordBits}
    (view :
      MemView linMem (t.mem state)
        (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a))
    (called : cCallMeaning oracle entry (t.world state) args linMem = some outcome)
    (machine : cCallMeaning oracle entry (t.world state) args (t.mem state) = some machOut)
    (pc : t.pc final = retAddr) (running : t.exitStatus final = none)
    (spKept : t.regs final t.sp = some sp)
    (kept : ∀ r ∈ t.keptRegs, t.regs final r = t.regs state r)
    (world : t.world final = machOut.world) (mem : t.mem final = machOut.mem)
    (defined : ∀ a, t.undef final a = false) :
    t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes) retAddr t.retBytes hidden
      { outcome with results := [] } final := by
  let input : CCallExitInput t :=
    { oracle, entry, state, final, sp, retAddr, args, linMem, hidden, outcome, machOut, res := [] }
  have facts : CCallExitFacts t input :=
    { view, called, machine, pc, running, spKept, kept, world, mem, defined
      resOk := fun _ _ h => absurd h (Nat.not_lt_zero _) }
  exact ExitOk.of_cCall_core t noRet input facts

end SelTarget

end Millipede.Backend
