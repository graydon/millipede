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

/-- **A call of C that Lin makes on its view of memory is the machine's.** When Lin's memory is a
view of the machine's, the call that Lin's memory lets through is let through by the machine's,
gives the same results and events, and writes the same answer where Lin sees it, and the bytes
that Lin cannot see are as they were. -/
public theorem cCallMeaning_view {wordBits : Nat} {oracle : Oracle} {entry : CEntry} {world : World}
    {args : List (BitVec wordBits)} {linMem machMem : Memory} {hidden : Nat → Bool}
    {outcome : CallOutcome wordBits} (view : MemView linMem machMem hidden)
    (called : cCallMeaning oracle entry world args linMem = some outcome) :
    ∃ machOut,
      cCallMeaning oracle entry world args machMem = some machOut ∧
        machOut.results = outcome.results ∧
        machOut.world = outcome.world ∧
        machOut.mem.regions = machMem.regions ∧
        (∀ a, hidden a = false → machOut.mem.bytes a = outcome.mem.bytes a) ∧
        (∀ a, hidden a = true → machOut.mem.bytes a = machMem.bytes a) ∧
        (∀ a,
          outcome.mem.readable a 1 = true → machOut.mem.readable a 1 = true ∧ hidden a = false) ∧
        (∀ a, outcome.mem.writable a 1 = true → machOut.mem.writable a 1 = true) := by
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
    generalize args.map (·.toNat) = words at *; generalize entry.buffers words = buffers at *
    have linRegions :=
      (writeBuffers_bytes words 0 buffers.writes linMem linMem extern.answer.bytesOut).1
    have regions :=
      (writeBuffers_bytes words 0 buffers.writes machMem linMem extern.answer.bytesOut).1
    refine ⟨_, rfl, rfl, rfl, regions, fun a nh => ?_, fun a ih => ?_, fun a h => ?_, fun a h => ?_⟩
    · exact (writeBuffers_bytes words a buffers.writes machMem linMem _).2.2 (view.agree a nh)
    · refine (writeBuffers_bytes words a buffers.writes machMem linMem _).2.1 fun buf hb ins => ?_
      have :=
        MemView.visibleOfWritable view (SyscallBuffers.writes_writable access buf hb) ins.1 ins.2;
      simp [ih] at this
    · rw [Memory.readable, linRegions] at h; obtain ⟨r, v⟩ := view.readable a h
      exact ⟨by simpa [Memory.readable, regions] using r, v⟩
    · rw [Memory.writable, linRegions] at h
      simpa [Memory.writable, regions] using view.writable a h
  · cases called

/-- **A call of C keeps the code.** It writes only buffers that may be written, so it keeps the
regions and every byte that may not be written. -/
public theorem MemKept.of_cCallMeaning {wordBits : Nat} {oracle : Oracle} {entry : CEntry} {world : World}
    {args : List (BitVec wordBits)} {mem : Memory} {outcome : CallOutcome wordBits}
    (called : cCallMeaning oracle entry world args mem = some outcome) :
    MemKept mem outcome.mem := by
  unfold cCallMeaning at called; simp only at called
  split at called
  · rename_i ok; simp only [Option.some.injEq] at called; subst called
    refine
      ⟨(writeBuffers_bytes _ 0 _ mem mem _).1, fun a notWritable =>
        (writeBuffers_bytes _ a _ mem mem _).2.1 fun buf hbuf inside => by
          have :=
            writable_iff.mp (SyscallBuffers.writes_writable ok.2 buf hbuf)
              (a - buf.addr (args.map (·.toNat))) (by omega)
          rw [show buf.addr (args.map (·.toNat)) + (a - buf.addr (args.map (·.toNat))) = a by
              omega] at this
          simp [this] at notWritable⟩
  · cases called

/-- Shared `ExitOk` proof for `ExitOk.of_cCall` and `ExitOk.of_cCallHidden`. -/
private theorem ExitOk.of_cCall_core (t : SelTarget) (noRet : t.retBytes = 0)
    {oracle entry state final sp retAddr args linMem hidden}
    {outcome machOut : CallOutcome t.wordBits} (res : List (BitVec t.wordBits))
    (view :
      MemView linMem (t.mem state)
        (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a))
    (called : cCallMeaning oracle entry (t.world state) args linMem = some outcome)
    (machine : cCallMeaning oracle entry (t.world state) args (t.mem state) = some machOut)
    (pc : t.pc final = retAddr) (running : t.exitStatus final = none)
    (spKept : t.regs final t.sp = some sp)
    (kept : ∀ r ∈ t.keptRegs, t.regs final r = t.regs state r)
    (resOk :
      machOut.results = outcome.results →
        ∀ i (h : i < res.length) (h' : i < t.kit.conv.results.length),
          t.regs final t.kit.conv.results[i] = some res[i])
    (world : t.world final = machOut.world) (mem : t.mem final = machOut.mem)
    (defined : ∀ a, t.undef final a = false) :
    t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes) retAddr t.retBytes hidden
      { outcome with results := res } final := by
  have noStack : ∀ low a, inRange low t.retBytes a = false := by simp [inRange, noRet]
  simp only [noStack, Bool.or_false] at view
  obtain ⟨machOut', machine', same, sameWorld, regions, visible, hiddenBytes, readable, writable⟩ :=
    cCallMeaning_view view called
  obtain rfl : machOut' = machOut := Option.some.inj (machine'.symm.trans machine)
  refine
    { pc, running,
      spKept := by
        rw [spKept]; simp [noRet],
      kept, results := resOk same, world := world.trans sameWorld, regions := by rw [mem, regions],
      defined,
      mem := fun a _ => by
        rw [mem];
        cases h : hidden a <;>
          first
          | simpa using visible a h
          | simpa using hiddenBytes a h,
      readable := fun a h =>
        let ⟨mr, nh⟩ := readable a h;
        ⟨by simpa [Memory.readable, mem] using mr, nh⟩,
      writable := fun a h => by simpa [Memory.writable, mem] using writable a h }

/-- **The state a call of C returns in.** On a target whose call takes no bytes of stack for its
return address, a final state whose registers, events and memory are what the machine's call of the
entry gives has the exit that `ExitOk` asks for, for the outcome that Lin's call gives on its view
of the machine's memory. The caller shows that the stack pointer and the kept registers are as
before, and that the result registers hold the results. -/
public theorem ExitOk.of_cCall (t : SelTarget) (noRet : t.retBytes = 0) {oracle : Oracle} {entry : CEntry}
    {state final : t.State} {sp retAddr : BitVec t.wordBits} {args : List (BitVec t.wordBits)}
    {linMem : Memory} {hidden : Nat → Bool} {outcome machOut : CallOutcome t.wordBits}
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
      final :=
  ExitOk.of_cCall_core t noRet outcome.results view called machine pc running spKept kept
    (fun same i h h' =>
      (results i
            (by
              rw [same]; exact h)
            h').trans
        (by simp [same]))
    world mem defined

/-- **The state a call of C returns in, without the result words**, as `ExitOk.of_cCall` says, for a
function that returns through a hidden pointer on a target whose convention does not give it
back: the caller reads no result register. -/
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
      { outcome with results := [] } final :=
  ExitOk.of_cCall_core t noRet [] view called machine pc running spKept kept
    (fun _ _ h => absurd h (Nat.not_lt_zero _)) world mem defined

end SelTarget

end Millipede.Backend
