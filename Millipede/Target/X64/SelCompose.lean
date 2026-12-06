module

public import Millipede.Target.X64.SelRunsIn

/-!
# The pieces of selection compose

`select_of_pieces` proves that `SelectEntry.Statement`, `SelectStep.Statement`,
`SelectCall.Statement` and `SelectReturn.Statement` give `Select.Statement`. The proof follows Lin's run from its entry to its `ret`. The prologue
runs by `SelectEntry`, and then `run_composes` takes one Lin instruction at a time: a straight
instruction's pattern runs on the machine by `SelectStep` and `CodeStepsIn.machine`, a call or a
system call by `SelectCall`, and the `ret` by `SelectReturn`. Along the way the machine state
agrees with Lin's, sits at the address of the next pattern, keeps its code placed and keeps `rsp`
in the call's stack.

A call may end the process at an `exit` while Lin goes on, and then the run ends early. The
events of the machine are a prefix of Lin's at that point, and `run_world` shows that Lin's later
steps only add events, because a system call appends its event and the callees only append to the
world, as `CalleesRealise.appends` says.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

/-! ## Facts about the pieces' records -/

/-- An assembled function's first instruction is at offset zero. -/
theorem assembleUnchecked_offset_zero (instrs : List Instr) (out : AsmOut)
    (h : assembleUnchecked instrs = .ok out) : out.offsets.getD 0 0 = 0 := by
  unfold assembleUnchecked at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i items _
    generalize growJumps _ items = grown at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · cases h
      · rename_i result hresult
        cases h
        -- with no items the loop emits no bytes, and otherwise the first item is at zero
        cases grown with
        | nil =>
          simp only [itemOffsets, List.zip_nil_left, List.forIn_nil] at hresult
          cases hresult
          rfl
        | cons item rest => simp [itemOffsets]

/-- An assembled function's first instruction is at offset zero. -/
theorem assemble_offset_zero {instrs : List Instr} {asm : AsmOut}
    (h : assemble instrs = .ok asm) : asm.offsets.getD 0 0 = 0 := by
  unfold assemble at h
  split at h
  · cases h
  · rename_i out hout
    split at h
    · cases h
      exact assembleUnchecked_offset_zero instrs asm hout
    · cases h

/-- Agreement does not depend on `rip`. -/
theorem Agrees.withRip {ctx : SelCtx} {frameAt : FrameAt} {lin : Lin.State (Loc Reg) 64}
    {mach : MachState} (hagree : Agrees ctx frameAt lin mach) (rip : BitVec 64) :
    Agrees ctx frameAt lin { mach with rip } := by
  cases hagree
  constructor <;> assumption

/-- In an agreeing state `rsp` is the body's, which lies in the call's stack. -/
theorem Agrees.rspIn {ctx : SelCtx} {frameAt : FrameAt} {lin : Lin.State (Loc Reg) 64}
    {mach : MachState} (hagree : Agrees ctx frameAt lin mach) :
    RspIn frameAt.low frameAt.top mach :=
  ⟨frameAt.rsp, hagree.rsp, hagree.stackWritable.1, by have := hagree.frameTop; omega⟩

/-- An early exit stays one against an outcome whose events extend the outcome's. -/
theorem ExitedEarly.extend {outcome outcome' : CallOutcome 64} {final : MachState}
    (hexit : ExitedEarly outcome final) (hworld : outcome.world <+: outcome'.world) :
    ExitedEarly outcome' final :=
  ⟨hexit.ended, hexit.eventsPrefix.trans hworld, hexit.lastExits⟩

/-! ## Lin's events only grow -/

/-- A system call appends its event to the world. -/
theorem perform_world {width : Nat} {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {mem : Memory} {args : List (Word width)} {out : CallOutcome width}
    (hperform : spec.perform oracle world mem args = some out) : world <+: out.world := by
  unfold SyscallSpec.perform at hperform
  split at hperform
  · cases hperform
  · simp only at hperform
    split at hperform
    · cases hperform
      exact List.prefix_append _ _
    · cases hperform

/-- The events a Lin configuration has made: a running state's or a return's. -/
def configWorld {L : Type} {width : Nat} : Lin.Config L width → World
  | .running state => state.world
  | .returned out => out.outcome.world

/-- One step of Lin only adds events, when every call of a symbol the code calls does. -/
theorem step_world {L : Type} [DecidableEq L] {width : Nat} {setting : Lin.Setting L width}
    {code : List (Lin.Instr L)}
    (appends : ∀ sym ∈ callSyms code, ∀ world args mem outcome,
      setting.calls sym world args mem = some outcome → world <+: outcome.world)
    {state : Lin.State L width} {config : Lin.Config L width}
    (hstep : Lin.step setting code state = some config) : state.world <+: configWorld config := by
  unfold Lin.step at hstep
  split at hstep
  · cases hstep
  · rename_i instr found
    cases instr <;> simp only [Lin.State.next, Lin.State.jump] at hstep
    -- a call or a system call appends, and the other instructions keep the world
    case call sym args dsts =>
      split at hstep
      · cases hstep
      · rename_i outcome houtcome
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep
        exact appends _ (mem_callSyms found) _ _ _ _ houtcome
    case syscall args dst =>
      split at hstep
      · cases hstep
      · rename_i outcome houtcome
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep
        exact perform_world houtcome
    all_goals first
      | (cases hstep; exact List.prefix_refl _)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep; exact List.prefix_refl _)
      | (split at hstep <;>
          first
            | (cases hstep; exact List.prefix_refl _)
            | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep; exact List.prefix_refl _))

/-- A run of Lin only adds events, when every call of a symbol the code calls does. -/
theorem run_world {L : Type} [DecidableEq L] {width : Nat} {setting : Lin.Setting L width}
    {code : List (Lin.Instr L)}
    (appends : ∀ sym ∈ callSyms code, ∀ world args mem outcome,
      setting.calls sym world args mem = some outcome → world <+: outcome.world) :
    ∀ (steps : Nat) (config last : Lin.Config L width),
      Lin.runSteps setting code steps config = some last → configWorld config <+: configWorld last
  | 0, config, last, hrun => by
    simp only [Lin.runSteps, Option.some.injEq] at hrun
    exact hrun ▸ List.prefix_refl _
  | steps + 1, .returned out, last, hrun => by
    simp only [Lin.runSteps, Option.some.injEq] at hrun
    exact hrun ▸ List.prefix_refl _
  | steps + 1, .running state, last, hrun => by
    simp only [Lin.runSteps] at hrun
    split at hrun
    · cases hrun
    · rename_i config hstep
      exact (step_world appends hstep).trans (run_world appends steps config last hrun)

/-- A step of Lin that goes on runs a straight instruction, a call or a system call. -/
theorem step_running_kind {setting : Lin.Setting (Loc Reg) 64} {code : List (Lin.Instr (Loc Reg))}
    {state state' : Lin.State (Loc Reg) 64}
    (hstep : Lin.step setting code state = some (.running state')) :
    (code[state.pc]?).any isStraight = true ∨
      (code[state.pc]?).any (fun instr => instr matches .call .. | .syscall ..) = true := by
  unfold Lin.step at hstep
  split at hstep
  · cases hstep
  · rename_i instr hget
    rw [hget]
    cases instr <;> simp [isStraight] at hstep ⊢

/-! ## The run -/

/-- **Lin's run from an agreeing state is the machine's.** From a machine state that agrees with
a running Lin state, at the address of its next pattern and with the code placed, a run of Lin
that returns `last` is answered by a run of the machine that returns as `ExitOk` says with what
the caller sees of `last`, or ends the process on the way, and keeps `rsp` in the call's stack.

The proof is an induction over the number of Lin's steps. Each step is answered by the piece for
its kind of instruction, and the state it reaches agrees again and sits at the next pattern, with
the code still placed because no machine step writes a byte that may not be written. -/
theorem run_composes (stepPiece : SelectStep.Statement) (callPiece : SelectCall.Statement)
    (returnPiece : SelectReturn.Statement)
    {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {asm : AsmOut} {env : MachEnv}
    {placement : Placement} {calls : CallEnv 64} {bytes : List UInt8}
    (placed : SelPlaced ⟨fn, instrs, asm, env, placement, calls⟩)
    (hpatch : patchedBytes placement asm = some bytes)
    (hpiece : ⟨placement.codeBase, bytes⟩ ∈ placement.code)
    {entry : MachState} {rsp retAddr : BitVec 64} {args : List (BitVec 64)}
    {callerHidden : Nat → Bool} {junk : Nat → Loc Reg → Word 64}
    (hentry : EntryOk entry.rip.toNat args retAddr (stackNeed placement fn) entry rsp)
    {frameAt : FrameAt}
    (hframe : FrameAt.ofEntry (Frame.ofFn fn) entry rsp (stackNeed placement fn) callerHidden =
      frameAt)
    {last out : Lin.Returned 64}
    (hleave : Lin.Config.leave (L := Loc Reg) (frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset)
      (Frame.ofFn fn).dataBytes (.returned last) = .returned out) :
    ∀ (count : Nat) (lin : Lin.State (Loc Reg) 64) (mach : MachState),
      CodeIn env mach.mem placement.code → Agrees (SelCtx.ofFn fn) frameAt lin mach →
      mach.rip = patternAddr placement asm fn lin.pc →
      Lin.runSteps (frameSetting env calls fn frameAt junk) fn.code count (.running lin) =
        some (.returned last) →
      ∃ (steps : Nat) (final : MachState), stepN env steps mach = some final ∧
        (ExitOk entry rsp retAddr (stackNeed placement fn) callerHidden out.outcome final ∨
          ExitedEarly out.outcome final) ∧
        RspWithin env mach steps frameAt.low frameAt.top := by
  subst hframe
  intro count
  induction count with
  | zero =>
    intro lin mach _ _ _ hrun
    simp [Lin.runSteps] at hrun
  | succ count ih =>
    intro lin mach hcode hagree hrip hrun
    simp only [Lin.runSteps] at hrun
    split at hrun
    · cases hrun
    rename_i config hstep
    cases config with
    | returned returned =>
      -- the `ret`: the epilogue returns to the caller
      simp only [Lin.runSteps_returned, Option.some.injEq, Lin.Config.returned.injEq] at hrun
      subst hrun
      obtain ⟨steps, final, hsteps, hwithin, hexit⟩ := returnPiece fn instrs asm env placement
        calls entry rsp retAddr args callerHidden junk lin mach out placed hentry hcode hagree hrip
        (by rw [hstep, Option.map_some, hleave])
      exact ⟨steps, final, hsteps, .inl hexit, hwithin⟩
    | running lin' =>
    rcases step_running_kind hstep with hstraight | hcall
    · -- a straight instruction: its pattern runs in `stepCode`, and so on the machine
      obtain ⟨mach', hcodeSteps, hagree'⟩ := stepPiece fn instrs _ env calls junk lin lin' mach
        placed.selected hagree hstraight hstep
      obtain ⟨first, hfirst, hwithinFirst⟩ := CodeStepsIn.machine placed.assembled hpatch hpiece
        hcodeSteps hcode hagree.running hagree'.rspIn
      have hself : ({ mach with rip := codeAddr placement asm (patternStart fn lin.pc) } :
          MachState) = mach := by
        show { mach with rip := patternAddr placement asm fn lin.pc } = mach
        rw [← hrip]
      rw [hself] at hfirst hwithinFirst
      obtain ⟨rest, final, hrest, hend, hwithinRest⟩ := ih lin' _
        (CodeIn.of_kept hcode (MemKept.of_stepN first hfirst)) (hagree'.withRip _) rfl hrun
      exact ⟨first + rest, final, by rw [stepN_add, hfirst, Option.bind_some]; exact hrest, hend,
        RspWithin.append hwithinFirst hfirst hwithinRest⟩
    · -- a call or a system call: the machine runs the callee, or ends the process on the way
      have hroom := hentry.stackRoom.1
      obtain ⟨first, mach', hfirst, hwithinFirst, hcase⟩ := callPiece fn instrs asm env
        placement calls _ junk lin lin' mach placed hcode hagree hrip hcall
        (by simp only [FrameAt.ofEntry]; omega) (by simp only [FrameAt.ofEntry]; omega) hstep
      rcases hcase with ⟨hrip', hagree'⟩ | hexit
      · obtain ⟨rest, final, hrest, hend, hwithinRest⟩ := ih lin' mach'
          (CodeIn.of_kept hcode (MemKept.of_stepN first hfirst)) hagree' hrip' hrun
        exact ⟨first + rest, final, by rw [stepN_add, hfirst, Option.bind_some]; exact hrest,
          hend, RspWithin.append hwithinFirst hfirst hwithinRest⟩
      · -- Lin goes on after the exit, and only adds events
        have hworld := run_world placed.callees.appends count _ _ hrun
        simp only [Lin.Config.leave, Lin.Config.returned.injEq] at hleave
        subst hleave
        exact ⟨first, mach', hfirst, .inr (hexit.extend hworld), hwithinFirst⟩

/-- The Lin setting of the frame a selected function's entry places is the setting of its meaning:
the data block is where `dataAddrAt` puts it. -/
theorem frameSetting_ofEntry (env : MachEnv) (calls : CallEnv 64) (fn : Lin.Fn (Loc Reg))
    (entry : MachState) (rsp : BitVec 64) (need : Nat) (callerHidden : Nat → Bool)
    (junk : Nat → Loc Reg → Word 64) (hwrap : rsp.toNat + 8 < 2 ^ 64) :
    frameSetting env calls fn (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden) junk =
      { oracle := env.oracle, syscalls := env.syscalls, calls,
        dataAddr := dataAddrAt (Frame.ofFn fn) rsp, junk,
        clobbered := Backend.x64Regs.callClobbers } := by
  simp only [frameSetting, FrameAt.ofEntry, dataAddrAt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **The pieces give selection's correctness.** `SelectEntry`, `SelectStep`, `SelectCall` and
`SelectReturn` give `Select.Statement`.

From an entry under the C convention, Lin's meaning gives a run from Lin's entry to a `ret`. The
prologue runs on the machine to the first pattern by `SelectEntry` and `CodeStepsIn.machine`,
starting at the function's address because the first instruction is at offset zero, and
`run_composes` answers the rest of Lin's run. -/
theorem select_of_pieces : SelectStep.Statement → SelectEntry.Statement →
    SelectCall.Statement → SelectReturn.Statement → Select.Statement := by
  intro stepPiece entryPiece callPiece returnPiece
  intro fn instrs asm env placement bytes calls hsel hasm hpatch hpiece hcallees
  intro entry rsp retAddr args linMem hidden outcome hcode hentry hview hdefined hmeaning
  obtain ⟨junk, out, ⟨⟨count, hrun⟩, -⟩, rfl⟩ := hmeaning
  have placed : SelPlaced ⟨fn, instrs, asm, env, placement, calls⟩ :=
    ⟨hsel, hasm, ⟨bytes, hpatch, hpiece⟩, hcallees⟩
  -- the entry is at the function's address, which the pieces read off `rip`
  have hwrapCode := (hcode _ hpiece).noWrap
  have hripNat : entry.rip.toNat = placement.codeBase := by
    rw [hentry.rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hwrapCode; omega)]
  have hentryAt : EntryOk entry.rip.toNat args retAddr (stackNeed placement fn) entry rsp :=
    hripNat ▸ hentry
  -- Lin's run from its entry, in the setting of the frame
  have hsetting := frameSetting_ofEntry env calls fn entry rsp (stackNeed placement fn) hidden
    junk hentry.noWrap
  simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
  obtain ⟨lin, hlin, config, hconfig, hleave⟩ := hrun
  rw [← hsetting] at hconfig
  have hdata : (FrameAt.ofEntry (Frame.ofFn fn) entry rsp (stackNeed placement fn) hidden).rsp.toNat
      + (Frame.ofFn fn).dataOffset = dataAddrAt (Frame.ofFn fn) rsp := by
    have := congrArg Lin.Setting.dataAddr hsetting
    exact this
  cases config with
  | running _ => simp [Lin.Config.leave] at hleave
  | returned last =>
  -- the prologue
  obtain ⟨mach, hprologue, hagree⟩ := entryPiece fn instrs env calls junk entry rsp retAddr
    (stackNeed placement fn) args linMem hidden lin hsel (by simp [stackNeed]) hentryAt hview
    hdefined (by rw [hsetting]; exact hlin)
  obtain ⟨first, hfirst, hwithinFirst⟩ := CodeStepsIn.machine hasm hpatch hpiece hprologue hcode
    hentry.running hagree.rspIn
  have hstart : ({ entry with rip := codeAddr placement asm 0 } : MachState) = entry := by
    simp only [codeAddr, assemble_offset_zero hasm, Nat.add_zero]
    rw [← hentry.rip]
  rw [hstart] at hfirst hwithinFirst
  -- the body, from Lin's first instruction
  have hpc : lin.pc = 0 := by
    simp only [Lin.Fn.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hlin
    obtain ⟨_, _, _, _, rfl⟩ := hlin
    rfl
  obtain ⟨rest, final, hrest, hend, hwithinRest⟩ := run_composes stepPiece callPiece returnPiece
    placed hpatch hpiece hentryAt rfl (by rw [hdata]; exact hleave) count lin _
    (CodeIn.of_kept hcode (MemKept.of_stepN first hfirst)) (hagree.withRip _) (by rw [hpc]; rfl)
    hconfig
  exact ⟨first + rest, final, by rw [stepN_add, hfirst, Option.bind_some]; exact hrest, hend,
    RspWithin.append hwithinFirst hfirst hwithinRest⟩

end Millipede.X64
