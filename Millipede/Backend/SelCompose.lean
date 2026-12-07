module

public import Millipede.Backend.SelSyscall

/-!
# Selection is correct, for every target

`Backend.select_correct` proves `SelectCorrect` for every target that proves its `Laws` and
`Patterns`, by following Lin's run from its entry to its `ret`. The prologue runs by
`selectEntry`, and `run_composes` answers one Lin instruction at a time with `selectStep`,
`call_pattern`, `syscall_pattern` or `selectReturn`, keeping the machine at the start of the next
pattern in agreement with Lin. When a call ends the process at an `exit` while Lin goes on, the run ends early, and
`run_world` shows that Lin's later steps only add events.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Lin's events only grow -/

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
    -- a call or a system call appends, and the other instructions keep the world
    cases instr <;> simp only [Lin.State.next, Lin.State.jump] at hstep <;> (repeat' split at hstep)
      <;> simp only [Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hstep
      <;> (try obtain ⟨_, _, rfl⟩ := hstep) <;> (try subst hstep)
      <;> first
        | exact List.prefix_refl _
        | exact appends _ (mem_callSyms found) _ _ _ _ ‹_›
        | (obtain ⟨-, _, _, _, _, -, -, world, -⟩ := perform_shape ‹_›
           exact world ▸ List.prefix_append _ _)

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

/-- A step of Lin that goes on runs an instruction that neither calls nor returns, a call or a
system call. -/
theorem step_running_kind {L : Type} [DecidableEq L] {setting : Lin.Setting L 64}
    {code : List (Lin.Instr L)} {state state' : Lin.State L 64}
    (hstep : Lin.step setting code state = some (.running state')) :
    (code[state.pc]?).any instrStraight = true ∨
      (∃ sym args dsts, code[state.pc]? = some (.call sym args dsts)) ∨
      ∃ args dst, code[state.pc]? = some (.syscall args dst) := by
  unfold Lin.step at hstep
  split at hstep
  · cases hstep
  · rename_i instr hget
    rw [hget]
    cases instr <;> simp [instrStraight] at hstep ⊢

/-! ## The run -/

/-- **Lin's run from an agreeing state is the machine's.** From a machine state at the start of
the pattern of a running Lin state's next instruction, agreeing with it, a run of Lin that
returns `last` is answered by a run of the machine that returns as `ExitOk` says, or ends the
process on the way, and keeps the stack pointer in the call's stack. The proof is an induction
over Lin's steps. -/
theorem run_composes {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) (image : t.SelImage)
    (placed : t.SelPlaced image) (run : t.EntryRun) (headed : t.State)
    (room : t.stackNeed image.placement image.fn ≤ run.sp.toNat) {last out : Lin.Returned 64}
    (hleave : Lin.Config.leave (L := Loc t.Reg) (t.dataAddrAt (t.frameOf image.fn) run.sp)
      (t.frameOf image.fn).dataBytes (.returned last) = .returned out) :
    ∀ (count : Nat) (lin : Lin.State (Loc t.Reg) 64) (mach : t.State),
      t.AtPattern image (run.frameAt (t.frameOf image.fn) (t.stackNeed image.placement image.fn)
        headed) lin mach →
      Lin.runSteps (run.setting image) image.fn.code count (.running lin) = some (.returned last) →
      ∃ steps final, t.stepN image.env steps mach = some final ∧
        (t.ExitOk run.entry run.sp run.retAddr (t.stackNeed image.placement image.fn)
          run.callerHidden out.outcome final ∨ t.ExitedEarly out.outcome final) ∧
        t.SpWithin image.env mach steps
          (run.sp.toNat + t.retBytes - t.stackNeed image.placement image.fn)
          (run.sp.toNat + t.retBytes) := by
  intro count
  induction count with
  | zero => intro lin mach _ hrun; simp [Lin.runSteps] at hrun
  | succ count ih =>
  intro lin mach at_ hrun
  simp only [Lin.runSteps] at hrun
  split at hrun
  · cases hrun
  rename_i config hstep
  cases config with
  | returned returned =>
    -- the `ret`: the epilogue returns to the caller
    simp only [Lin.runSteps_returned, Option.some.injEq, Lin.Config.returned.injEq] at hrun
    subst hrun
    obtain ⟨steps, final, hsteps, within, exit⟩ := selectReturn laws patterns image placed run
      (t.stackNeed image.placement image.fn) headed at_ (by rw [hstep, Option.map_some, hleave])
    exact ⟨steps, final, hsteps, .inl exit, within⟩
  | running lin' =>
  -- the machine answers Lin's step, reaching the next pattern or ending the process
  obtain ⟨first, mach', ran, within, next⟩ : ∃ steps mach', t.CallStepDone image
      (run.frameAt (t.frameOf image.fn) (t.stackNeed image.placement image.fn) headed) lin' mach
      steps mach' := by
    have callAt : t.CallStepAt image _ lin lin' mach := ⟨placed, at_,
      by simp only [EntryRun.frameAt]; omega, by simp only [EntryRun.frameAt]; omega, run.junk, hstep⟩
    rcases step_running_kind hstep with straight | ⟨_, _, _, hget⟩ | ⟨_, _, hget⟩
    · obtain ⟨mach', codeRun, agrees'⟩ := selectStep laws patterns image _ run.junk placed.selected
        at_.agrees straight hstep
      exact Reached.done laws placed ⟨rfl, SpWithin.zero at_.agrees.spIn, at_.pc,
        at_.agrees.running, at_.codeIn⟩ codeRun agrees'
    · exact call_pattern laws patterns callAt hget
    · exact syscall_pattern laws patterns callAt hget
  rcases next with at' | exit
  · obtain ⟨rest, final, hrest, hend, withinRest⟩ := ih lin' mach' at' hrun
    exact ⟨first + rest, final, by rw [stepN_add, ran, Option.bind_some]; exact hrest, hend,
      within.append ran withinRest⟩
  · -- Lin goes on after the exit, and only adds events
    have world := run_world placed.callees.appends count _ _ hrun
    simp only [Lin.Config.leave, Lin.Config.returned.injEq] at hleave
    subst hleave
    exact ⟨first, mach', ran, .inr (exit.extend world), within⟩

end SelTarget

/-- **Selection is correct for every target that proves its laws and patterns.** When the selector
accepts a Lin function and the assembler assembles its instructions, the patched bytes placed in
executable memory realise the function's Lin meaning, with the stack `stackNeed` gives, provided
the symbols its calls name realise theirs. The prologue runs to the first pattern by
`selectEntry`, starting at the function's address because the first instruction is at offset
zero, and `run_composes` answers the rest of Lin's run. -/
theorem select_correct (t : SelTarget) (laws : t.Laws) (patterns : t.Patterns) :
    t.SelectCorrect := by
  intro fn instrs asm env placement bytes calls hsel hasm haligned hpatch hpiece hcallees
  intro entry sp retAddr args linMem hidden outcome hcode hentry hview hdefined hmeaning
  obtain ⟨junk, out, ⟨⟨count, hrun⟩, -⟩, rfl⟩ := hmeaning
  let image : t.SelImage := ⟨fn, instrs, asm, env, placement, calls⟩
  let run : t.EntryRun := ⟨entry, sp, retAddr, args, hidden, junk⟩
  have placed : t.SelPlaced image := ⟨hsel, hasm, haligned, ⟨bytes, hpatch, hpiece⟩, hcallees⟩
  -- Lin's run from its entry
  simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
  obtain ⟨lin, hlin, config, hconfig, hleave⟩ := hrun
  cases config with
  | running _ => simp [Lin.Config.leave] at hleave
  | returned last =>
  -- the prologue, from the function's address
  obtain ⟨headed, mach, prologue, agrees⟩ := SelTarget.selectEntry laws patterns image run
    (t.stackNeed placement fn) hsel (Nat.le_add_right _ _)
    (addr := placement.codeBase) ⟨hentry, hview, hdefined⟩ hlin
  obtain ⟨first, hfirst, withinFirst⟩ := prologue.machine laws (placed.placedIn hcode)
    hentry.running agrees.spIn
  rw [show SelTarget.codeAddr placement asm 0 = t.pc entry by
    rw [hentry.pc, SelTarget.codeAddr, laws.offset_zero _ _ hasm, Nat.add_zero], laws.withPc_pc]
    at hfirst withinFirst
  -- the body, from Lin's first instruction
  obtain ⟨rest, final, hrest, hend, withinRest⟩ := SelTarget.run_composes laws patterns image placed
    run headed hentry.stackRoom.1 hleave count lin _
    ⟨((placed.placedIn hcode).of_kept (SelTarget.MemKept.of_stepN laws first hfirst)).codeIn,
      agrees.withPc laws _, by rw [laws.pc_withPc, (SelTarget.fn_entry_some hlin).2.1]; rfl⟩ hconfig
  exact ⟨first + rest, final, by rw [SelTarget.stepN_add, hfirst, Option.bind_some]; exact hrest,
    hend, withinFirst.append hfirst withinRest⟩

end Millipede.Backend
