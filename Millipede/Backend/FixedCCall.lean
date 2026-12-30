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

/-- Inputs to `cCallMeaning`: the oracle, C function entry, world, argument words, and memory.
This is data. -/
public structure CCallCtx (wordBits : Nat) where
  /-- oracle answering extern calls -/
  oracle : Oracle
  /-- C function entry being called -/
  entry : CEntry
  /-- world before the call -/
  world : World
  /-- argument words passed to the C function -/
  args : List (BitVec wordBits)
  /-- memory before the call -/
  mem : Memory

/-- When Lin's memory is a view of the machine's, a C call accepted on Lin's memory is accepted on
the machine's memory and matches its results, world, and visible bytes while preserving hidden
bytes. -/
public theorem cCallMeaning_view {wordBits : Nat} {c : CCallCtx wordBits} {target : MemViewTarget}
    {outcome : CallOutcome wordBits} (view : MemView c.mem target.machMem target.hidden)
    (called : cCallMeaning c.oracle c.entry c.world c.args c.mem = some outcome) :
    ∃ machOut,
      cCallMeaning c.oracle c.entry c.world c.args target.machMem = some machOut ∧
        CCallViewOutcome target.machMem target.hidden outcome machOut := by
  cases c with
  | mk oracle entry world args linMem =>
    cases target with
    | mk machMem hidden =>
      dsimp only at view called ⊢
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
                  MemView.visibleOfWritable view (SyscallBuffers.writes_writable access buf hb)
                    ⟨ins.1, ins.2⟩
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
public theorem MemKept.of_cCallMeaning {wordBits : Nat} {c : CCallCtx wordBits}
    {outcome : CallOutcome wordBits}
    (called : cCallMeaning c.oracle c.entry c.world c.args c.mem = some outcome) :
    MemKept c.mem outcome.mem := by
  cases c with
  | mk oracle entry world args mem =>
    dsimp only at called ⊢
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
public structure CCallExitCtx (t : SelTarget) where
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

/-- Shared proof-only evidence for `ExitOk.of_cCall` and `ExitOk.of_cCallHidden` on a target
whose call pushes no return address onto the stack. This is proof-only evidence. -/
public structure CCallExitBase (t : SelTarget) (c : CCallExitCtx t) : Prop where
  /-- Lin's memory is a view of the machine's memory outside hidden and return-address bytes -/
  view :
    MemView c.linMem (t.mem c.state)
      (fun a => c.hidden a || inRange (c.sp.toNat - t.retBytes) t.retBytes a)
  /-- the call succeeds on Lin's memory with `c.outcome` -/
  called : cCallMeaning c.oracle c.entry (t.world c.state) c.args c.linMem = some c.outcome
  /-- the call succeeds on machine memory with `c.machOut` -/
  machine : cCallMeaning c.oracle c.entry (t.world c.state) c.args (t.mem c.state) = some c.machOut
  /-- the final program counter is the return address -/
  pc : t.pc c.final = c.retAddr
  /-- the machine has not exited -/
  running : t.exitStatus c.final = none
  /-- the stack pointer is preserved -/
  spKept : t.regs c.final t.sp = some c.sp
  /-- callee-saved registers are preserved -/
  kept : ∀ r ∈ t.keptRegs, t.regs c.final r = t.regs c.state r
  /-- the final world is the machine outcome's world -/
  world : t.world c.final = c.machOut.world
  /-- the final memory is the machine outcome's memory -/
  mem : t.mem c.final = c.machOut.mem
  /-- no memory byte is marked undefined in `c.final` -/
  defined : ∀ a, t.undef c.final a = false

/-- Builds `ExitOk` for a C call on a target whose call pushes no return address onto the stack. -/
private theorem ExitOk.of_cCall_core (t : SelTarget) (noRet : t.retBytes = 0) {c : CCallExitCtx t}
    (base : CCallExitBase t c) {res : List (BitVec t.wordBits)}
    (resOk :
      c.machOut.results = c.outcome.results →
        ∀ i (h : i < res.length) (h' : i < t.kit.conv.results.length),
          t.regs c.final t.kit.conv.results[i] = some res[i]) :
    t.ExitOk c.state (c.sp - BitVec.ofNat t.wordBits t.retBytes) c.retAddr t.retBytes c.hidden
      { c.outcome with results := res } c.final := by
  have noStack : ∀ low a, inRange low t.retBytes a = false := by simp [inRange, noRet]
  have view := base.view
  simp only [noStack, Bool.or_false] at view
  obtain ⟨machOut', machine', viewOut⟩ :=
    cCallMeaning_view (c := ⟨c.oracle, c.entry, t.world c.state, c.args, c.linMem⟩) (target :=
      ⟨t.mem c.state, c.hidden⟩) view base.called
  obtain rfl : machOut' = c.machOut := Option.some.inj (machine'.symm.trans base.machine)
  refine
    { pc := base.pc
      running := base.running
      spKept := by
        rw [base.spKept]
        simp [noRet]
      kept := base.kept
      results := resOk viewOut.sameResults
      world := base.world.trans viewOut.sameWorld
      regions := by rw [base.mem, viewOut.regions]
      defined := base.defined
      mem := fun a _ => by
        rw [base.mem]
        cases h : c.hidden a <;>
          first
          | simpa using viewOut.visible a h
          | simpa using viewOut.hiddenBytes a h
      readable := fun a h => by
        obtain ⟨mr, nh⟩ := viewOut.readable a h
        exact ⟨by simpa [Memory.readable, base.mem] using mr, nh⟩
      writable := fun a h => by simpa [Memory.writable, base.mem] using viewOut.writable a h }

/-- On a target whose call takes no stack bytes for its return address, a return state matching
the machine C call satisfies `ExitOk` for the Lin call outcome on its memory view. -/
public theorem ExitOk.of_cCall (t : SelTarget) (noRet : t.retBytes = 0) {c : CCallExitCtx t}
    (base : CCallExitBase t c)
    (results :
      ∀ i (h : i < c.machOut.results.length) (h' : i < t.kit.conv.results.length),
        t.regs c.final t.kit.conv.results[i] = some c.machOut.results[i]) :
    t.ExitOk c.state (c.sp - BitVec.ofNat t.wordBits t.retBytes) c.retAddr t.retBytes c.hidden
      c.outcome c.final :=
  ExitOk.of_cCall_core t noRet base fun same i h h' => by
    have hLen : i < c.machOut.results.length := by
      rw [same]
      exact h
    have hElem : c.machOut.results[i] = c.outcome.results[i] := by simp [same]
    exact (results i hLen h').trans (congrArg some hElem)

/-- On a target whose call takes no stack bytes for its return address, a return state for a
hidden-result C call satisfies `ExitOk` with no result words read from registers. -/
public theorem ExitOk.of_cCallHidden (t : SelTarget) (noRet : t.retBytes = 0) {c : CCallExitCtx t}
    (base : CCallExitBase t c) :
    t.ExitOk c.state (c.sp - BitVec.ofNat t.wordBits t.retBytes) c.retAddr t.retBytes c.hidden
      { c.outcome with results := [] } c.final :=
  ExitOk.of_cCall_core t noRet base fun _ _ h => absurd h (Nat.not_lt_zero _)

end SelTarget

end Millipede.Backend
