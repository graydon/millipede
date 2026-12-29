module

public import Millipede.Backend.SelSyscall

/-!
# Selection is correct, for every target

`Backend.select_correct` proves `SelectCorrect` for every target that proves its `Laws` and
`Patterns`, by following Lin's run from its entry to its `ret`. The prologue runs by
`selectEntry`, and `run_composes` answers one Lin instruction at a time with `selectStep`,
`call_pattern`, `syscall_pattern` or `selectReturn`, keeping the machine at the start of the next
pattern in agreement with Lin. When a call ends the process at an `exit` while Lin goes on, the
run ends early, and `run_world` shows that Lin's later steps only add events.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Lin's events only grow -/

/-- The events a Lin configuration has made: a running state's or a return's. -/
private def configWorld {L : Type} {width : Nat} : Lin.Config L width → World
  | .running state => state.world
  | .returned out => out.outcome.world

/-- Parameters of a single Lin step for proving event monotonicity. This is data. -/
private structure StepWorldCtx (L : Type) (width : Nat) where
  /-- Lin execution setting -/
  setting : Lin.Setting L width
  /-- Lin instruction list -/
  code : List (Lin.Instr L)
  /-- Lin state before the step -/
  state : Lin.State L width
  /-- resulting Lin configuration -/
  config : Lin.Config L width

/-- One step of Lin only adds events, when every call of a symbol the code calls does. -/
private theorem step_world {L : Type} [DecidableEq L] {width : Nat} {c : StepWorldCtx L width}
    (appends :
      ∀ sym ∈ callSyms c.code,
        ∀ world args mem outcome,
          c.setting.calls sym world args mem = some outcome → world <+: outcome.world)
    (hstep : Lin.step c.setting c.code c.state = some c.config) :
    c.state.world <+: configWorld c.config := by
  rcases c with ⟨setting, code, state, config⟩
  unfold Lin.step at hstep
  split at hstep
  · cases hstep
  · rename_i instr found
    -- a call or a system call appends, and the other instructions keep the world
    cases instr <;> simp only [Lin.State.next, Lin.State.jump] at hstep <;>
      (repeat' split at hstep) <;>
      simp only [Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hstep <;>
      (try obtain ⟨_, _, rfl⟩ := hstep) <;>
      (try subst hstep) <;>
      first
      | exact List.prefix_refl _
      |
        exact
          appends _ (mem_callSyms found) state.world (Lin.Operand.evalList state.vals _) state.mem _
            ‹_›
      | ( obtain ⟨_, hu⟩ :=
            perform_unpacked (c :=
              ⟨setting.syscalls, setting.oracle, state.world, state.mem,
                Lin.Operand.evalList state.vals _⟩)
              ‹_›
          rw [hu.callShape.worldEq]
          exact List.prefix_append _ _)

/-- A run of Lin only adds events, when every call of a symbol the code calls does. -/
private theorem run_world {L : Type} [DecidableEq L] {width : Nat} {setting : Lin.Setting L width}
    {code : List (Lin.Instr L)}
    (appends :
      ∀ sym ∈ callSyms code,
        ∀ world args mem outcome,
          setting.calls sym world args mem = some outcome → world <+: outcome.world) :
    ∀ (steps : Nat) (config last : Lin.Config L width),
      Lin.runSteps setting code steps config = some last → configWorld config <+: configWorld last
  | 0, config, _, hrun | _ + 1, config@(.returned _), _, hrun => by
    simp only [Lin.runSteps, Option.some.injEq] at hrun
    cases hrun
    exact List.prefix_refl _
  | steps + 1, .running state, last, hrun => by
    simp only [Lin.runSteps] at hrun
    split at hrun
    · cases hrun
    exact
      (step_world (c := ⟨setting, code, state, _⟩) appends ‹_›).trans
        (run_world appends steps _ last hrun)

/-- Parameters of a running Lin step for classifying the current instruction. This is data. -/
private structure RunningStepCtx (L : Type) (wordBits : Nat) where
  /-- Lin execution setting -/
  setting : Lin.Setting L wordBits
  /-- Lin instruction list -/
  code : List (Lin.Instr L)
  /-- Lin state before the step -/
  state : Lin.State L wordBits
  /-- Lin state after the step -/
  state' : Lin.State L wordBits

/-- A step of Lin that goes on runs an instruction that neither calls nor returns, a call or a
system call. -/
private theorem step_running_kind {L : Type} [DecidableEq L] {wordBits : Nat}
    {c : RunningStepCtx L wordBits}
    (hstep : Lin.step c.setting c.code c.state = some (.running c.state')) :
    (c.code[c.state.pc]?).any instrStraight = true ∨
      (∃ sym args dsts cCall, c.code[c.state.pc]? = some (.call sym args dsts cCall)) ∨
      ∃ args dst, c.code[c.state.pc]? = some (.syscall args dst) := by
  unfold Lin.step at hstep
  split at hstep
  · cases hstep
  rw [‹c.code[c.state.pc]? = some _›]
  cases ‹Lin.Instr L› <;> simp [instrStraight] at hstep ⊢

/-! ## The run -/

/-- Outcome of simulating a full Lin run from an agreeing machine state to return or early exit.
This is proof-only evidence. -/
private structure RunComposesOut (t : SelTarget) (image : t.SelImage) (run : t.EntryRun)
    (out : Lin.Returned t.wordBits) (last : Lin.Returned t.wordBits) (count : Nat)
    (lin : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) (steps : Nat) (final : t.State) :
    Prop where
  /-- the machine runs from `mach` to `final` in `steps` steps -/
  ran : t.stepN image.env steps mach = some final
  /-- the machine either returns meeting `ExitOk` or exits early with a prefix of `out.outcome` -/
  outcome :
    t.ExitOk run.entry run.sp run.retAddr (t.stackNeed image.placement image.fn) run.callerHidden
        out.outcome final ∨
      t.ExitedEarly out.outcome final
  /-- the stack pointer stays within the call's stack throughout the run -/
  within :
    t.SpWithin image.env mach steps
      (run.sp.toNat + t.retBytes - t.stackNeed image.placement image.fn) (run.sp.toNat + t.retBytes)
  /-- step count is bounded by `2 * maxInstrLen` per Lin step plus potential and cost charges -/
  stepsLe :
    ∀ callCost potential perTick perStep,
      image.CostsLe callCost →
        Lin.CallsBounded image.fn.code callCost potential perTick perStep →
        steps + perTick * lin.cost ≤
          count * (2 * t.kit.maxInstrLen image.fn) + potential lin.pc + perTick * last.cost +
            perStep * count

/-- Parameters for simulating one running Lin step. This is data. -/
private structure StepLinCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- entry run context -/
  run : t.EntryRun
  /-- machine state after the prologue head -/
  headed : t.State
  /-- Lin state before the step -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the step -/
  mach : t.State

/-- Preconditions for `step_one_lin`. This is proof-only evidence. -/
private structure StepLinReq (t : SelTarget) (c : StepLinCtx t) : Prop where
  /-- the function image is placed in memory -/
  placed : t.SelPlaced c.image
  /-- the caller stack has enough room for the function and its callees -/
  room : t.stackNeed c.image.placement c.image.fn ≤ c.run.sp.toNat
  /-- the machine is at the start of `c.lin.pc`'s pattern agreeing with `c.lin` -/
  at_ :
    t.AtPattern c.image
      (c.run.frameAt (t.frameOf c.image.fn) (t.stackNeed c.image.placement c.image.fn) c.headed)
      c.lin c.mach
  /-- Lin takes one running step from `c.lin` to `c.lin'` -/
  hstep : Lin.step (c.run.setting c.image) c.image.fn.code c.lin = some (.running c.lin')

/-- One running Lin step is simulated by dispatching straight instructions, calls, and system
calls. -/
private theorem step_one_lin {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : StepLinCtx t} (req : StepLinReq t c) :
    ∃ steps mach',
      t.CallStepDone c.image
        (c.run.frameAt (t.frameOf c.image.fn) (t.stackNeed c.image.placement c.image.fn) c.headed)
        c.lin.pc c.lin' c.mach steps mach' := by
  let frameAt :=
    c.run.frameAt (t.frameOf c.image.fn) (t.stackNeed c.image.placement c.image.fn) c.headed
  have hroom := req.room
  have callAt : t.CallStepAt c.image frameAt c.lin c.lin' c.mach :=
    ⟨req.placed, req.at_, by
      simp only [frameAt, EntryRun.frameAt]
      omega, by
      simp only [frameAt, EntryRun.frameAt]
      omega, c.run.junk, req.hstep⟩
  rcases
    step_running_kind (c := ⟨c.run.setting c.image, c.image.fn.code, c.lin, c.lin'⟩) req.hstep with
    straight | ⟨sym, args, dsts, cCall, hget⟩ | ⟨args, dst, hget⟩
  · obtain ⟨mach', steps, reach⟩ :=
      selectStep laws patterns (c := ⟨c.image, frameAt, c.lin, c.lin', c.mach⟩)
        ⟨req.placed.selected, req.at_.agrees, straight, c.run.junk, req.hstep⟩
    have hstepsLe := reach.stepsLe
    exact
      Reached.done laws (c :=
        ⟨c.image, frameAt, c.lin', c.mach, c.mach, mach', 0, t.patternStart c.image.fn c.lin.pc,
          steps, c.lin.pc⟩)
        ⟨req.placed,
          ⟨rfl, SpWithin.zero req.at_.agrees.spIn, req.at_.pc, req.at_.agrees.running,
            req.at_.codeIn⟩,
          reach.codeRun, reach.agrees, fun _ _ => by
          dsimp only at hstepsLe ⊢
          omega⟩
  · exact
      call_pattern laws patterns (c :=
        ⟨c.image, frameAt, c.lin, c.lin', c.mach, sym, args, dsts, cCall⟩) callAt hget
  · exact
      syscall_pattern laws patterns (c := ⟨c.image, frameAt, c.lin, c.lin', c.mach, args, dst⟩)
        callAt hget

/-- Parameters of a potential drop across one running Lin step. This is data. -/
private structure PotentialCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- entry run context -/
  run : t.EntryRun
  /-- Lin state before the step -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- returned Lin result at the end of the run -/
  last : Lin.Returned t.wordBits
  /-- remaining Lin steps from `lin'` to `last` -/
  count : Nat

/-- Cost-accounting parameters for `Lin.CallsBounded`. This is data. -/
private structure CostParams where
  /-- step bound for each callee symbol -/
  callCost : String → Nat
  /-- code potential at each Lin PC -/
  potential : Nat → Nat
  /-- machine steps charged per Lin tick -/
  perTick : Nat
  /-- machine steps charged per Lin step -/
  perStep : Nat

/-- Along a running Lin step, the code potential drops by the instruction's callee charge plus any
cost increase, up to `cp.perStep`. -/
private theorem potential_falls {t : SelTarget} {c : PotentialCtx t}
    (hstep : Lin.step (c.run.setting c.image) c.image.fn.code c.lin = some (.running c.lin'))
    (hrun :
      Lin.runSteps (c.run.setting c.image) c.image.fn.code c.count (.running c.lin') =
        some (.returned c.last))
    {cp : CostParams}
    (bounded : Lin.CallsBounded c.image.fn.code cp.callCost cp.potential cp.perTick cp.perStep) :
    c.image.callCharge cp.callCost c.lin.pc + cp.potential c.lin'.pc + cp.perTick * c.lin.cost ≤
      cp.potential c.lin.pc + cp.perTick * c.lin'.cost + cp.perStep := by
  obtain ⟨instr, hget, hsc⟩ := Lin.step_running hstep
  have restCost := Lin.runSteps_cost_le c.count c.lin' c.last hrun
  have hfalls := bounded.falls _ _ hget _ hsc.1 restCost.1
  simp only [SelImage.callCharge, hget, Option.map_some, Option.getD_some, hsc.2, Nat.mul_add,
    Nat.mul_comm instr.charge] at hfalls ⊢
  omega

/-- Parameters fixed across the induction in `run_composes`. This is data. -/
private structure ComposeCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- entry run context -/
  run : t.EntryRun
  /-- machine state after the prologue head -/
  headed : t.State
  /-- returned Lin result before leaving the frame -/
  last : Lin.Returned t.wordBits
  /-- returned Lin result after leaving the frame -/
  out : Lin.Returned t.wordBits

/-- Preconditions fixed across the induction in `run_composes`. This is proof-only evidence. -/
private structure ComposeReq (t : SelTarget) (c : ComposeCtx t) : Prop where
  /-- the function image is placed in memory -/
  placed : t.SelPlaced c.image
  /-- the caller stack has enough room for the function and its callees -/
  room : t.stackNeed c.image.placement c.image.fn ≤ c.run.sp.toNat
  /-- leaving the frame turns `c.last` into `c.out` -/
  hleave :
    Lin.Config.leave (L := Loc t.Reg) (t.dataAddrAt (t.frameOf c.image.fn) c.run.sp)
        (t.frameOf c.image.fn).dataBytes (.returned c.last) =
      .returned c.out

/-- Parameters for closing `run_composes` when one step exits the process early. This is data. -/
private structure ComposeExitCtx (t : SelTarget) where
  /-- enclosing composition context -/
  base : ComposeCtx t
  /-- Lin state before the exiting step -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the exiting step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the exiting step -/
  mach : t.State
  /-- machine state after the exiting step -/
  mach' : t.State
  /-- remaining Lin steps after this step -/
  count : Nat
  /-- machine steps taken by this exiting step -/
  first : Nat

/-- Preconditions for `run_composes_exit`. This is proof-only evidence. -/
private structure ComposeExitReq (t : SelTarget) (e : ComposeExitCtx t) : Prop where
  /-- enclosing composition preconditions hold -/
  req : ComposeReq t e.base
  /-- Lin steps from `e.lin` to `e.lin'` -/
  hstep :
    Lin.step (e.base.run.setting e.base.image) e.base.image.fn.code e.lin = some (.running e.lin')
  /-- Lin finishes from `e.lin'` in `e.count` steps with `e.base.last` -/
  hrun :
    Lin.runSteps (e.base.run.setting e.base.image) e.base.image.fn.code e.count (.running e.lin') =
      some (.returned e.base.last)
  /-- the machine executed the exiting step -/
  stepDone :
    t.CallStepDone e.base.image
      (e.base.run.frameAt (t.frameOf e.base.image.fn)
        (t.stackNeed e.base.image.placement e.base.image.fn) e.base.headed)
      e.lin.pc e.lin' e.mach e.first e.mach'
  /-- the machine exited early with `e.lin'`'s outcome -/
  exit : t.ExitedEarly ⟨[], e.lin'.mem, e.lin'.world⟩ e.mach'

/-- An early exit during one step closes the composition bound for the full remaining Lin run. -/
private theorem run_composes_exit {t : SelTarget} {e : ComposeExitCtx t} (er : ComposeExitReq t e) :
    RunComposesOut t e.base.image e.base.run e.base.out e.base.last (e.count + 1) e.lin e.mach
      e.first e.mach' := by
  rcases e with ⟨c, lin, lin', mach, mach', count, first⟩
  rcases er with ⟨req, hstep, hrun, stepDone, exit⟩
  dsimp only at req hstep hrun stepDone exit ⊢
  have restCost := Lin.runSteps_cost_le count lin' c.last hrun
  have world := run_world req.placed.callees.appends count _ _ hrun
  have hleave := req.hleave
  simp only [Lin.Config.leave, Lin.Config.returned.injEq] at hleave
  have hworld : lin'.world <+: c.out.outcome.world := by
    rw [← hleave]
    exact world
  refine
    ⟨stepDone.ran, .inr (exit.extend hworld), stepDone.within,
      fun callCost potential perTick perStep le bounded => by
      have hstepLe := stepDone.stepsLe callCost le
      have hpot :=
        potential_falls (c := ⟨c.image, c.run, lin, lin', c.last, count⟩) hstep hrun (cp :=
          ⟨callCost, potential, perTick, perStep⟩) bounded
      have hcost := Nat.mul_le_mul_left perTick restCost.2
      dsimp only at hstepLe hpot
      rw [Nat.succ_mul, Nat.mul_succ]
      omega⟩

/-- **Lin's run from an agreeing state is the machine's.** From a machine state at the start of
the pattern of a running Lin state's next instruction, agreeing with it, a run of Lin that
returns `c.last` is answered by a run of the machine that returns as `ExitOk` says, or ends the
process on the way, and keeps the stack pointer in the call's stack, in as many instructions of
the selected code, twice over, as Lin's run takes steps, plus the steps of the callees it calls,
which a potential of the code bounds by the cost Lin's run charges. The proof is an induction over
Lin's steps. -/
private theorem run_composes {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : ComposeCtx t} (req : ComposeReq t c) :
    ∀ (count : Nat) (lin : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State),
      t.AtPattern c.image
          (c.run.frameAt (t.frameOf c.image.fn) (t.stackNeed c.image.placement c.image.fn) c.headed)
          lin mach →
        Lin.runSteps (c.run.setting c.image) c.image.fn.code count (.running lin) =
          some (.returned c.last) →
        ∃ steps final, RunComposesOut t c.image c.run c.out c.last count lin mach steps final := by
  intro count
  induction count with
  | zero =>
    intro lin mach _ hrun
    simp [Lin.runSteps] at hrun
  | succ count ih =>
    intro lin mach at_ hrun
    simp only [Lin.runSteps] at hrun
    split at hrun
    · cases hrun
    rename_i config hstep
    cases config with
    | returned
      returned =>
      simp only [Lin.runSteps_returned, Option.some.injEq, Lin.Config.returned.injEq] at hrun
      subst hrun
      obtain ⟨steps, final, retOut⟩ :=
        selectReturn laws patterns (c :=
          ⟨c.image, c.run, t.stackNeed c.image.placement c.image.fn, c.headed, lin, mach, c.out⟩)
          ⟨req.placed, at_, by rw [hstep, Option.map_some, req.hleave]⟩
      obtain ⟨-, -, costIs⟩ := Lin.step_returned hstep
      have hstepsLe := retOut.stepsLe
      exact
        ⟨steps, final, retOut.ran, .inl retOut.exitOk, retOut.within,
          fun callCost potential perTick perStep _ _ => by
          dsimp only at hstepsLe
          rw [costIs, Nat.succ_mul]
          omega⟩
    | running
      lin' =>
      obtain ⟨first, mach', stepDone⟩ :=
        step_one_lin laws patterns (c := ⟨c.image, c.run, c.headed, lin, lin', mach⟩)
          ⟨req.placed, req.room, at_, hstep⟩
      rcases stepDone.outcome with at' | exit
      · obtain ⟨rest, final, restOut⟩ := ih lin' mach' at' hrun
        refine
          ⟨first + rest, final, by
            rw [stepN_add, stepDone.ran, Option.bind_some]
            exact restOut.ran, restOut.outcome, stepDone.within.append stepDone.ran restOut.within,
            fun callCost potential perTick perStep le bounded => by
            have hstepLe := stepDone.stepsLe callCost le
            have hrestLe := restOut.stepsLe callCost potential perTick perStep le bounded
            have hpot :=
              potential_falls (c := ⟨c.image, c.run, lin, lin', c.last, count⟩) hstep hrun (cp :=
                ⟨callCost, potential, perTick, perStep⟩) bounded
            dsimp only at hstepLe hrestLe hpot
            rw [Nat.succ_mul, Nat.mul_succ]
            omega⟩
      · exact
          ⟨first, mach',
            run_composes_exit (e := ⟨c, lin, lin', mach, mach', count, first⟩)
              ⟨req, hstep, hrun, stepDone, exit⟩⟩

end SelTarget

/-- **Selection is correct for every target that proves its laws and patterns, in few steps.** When
the selector accepts a Lin function and the assembler assembles its instructions, the patched bytes
placed in executable memory realise the function's Lin meaning, with the stack `stackNeed` gives,
provided the symbols its calls name realise theirs, each within a cost. The prologue runs to the
first pattern by `selectEntry`, starting at the function's address because the first instruction
is at offset zero, and `run_composes` answers the rest of Lin's run, which takes the machine at most
twice the selected instructions for each instruction of Lin, and the steps of the callees it calls,
which a potential of the code bounds. -/
public theorem select_correct_within (t : SelTarget) (laws : t.Laws) (patterns : t.Patterns) :
    t.SelectCorrectWithin := by
  intro fn instrs asm env placement bytes calls cost linSteps ticks hsel hasm haligned hpatch hpiece
    hcallees entry sp retAddr args linMem hidden outcome hcode hentry hview hdefined hmeaning
  obtain ⟨junk, out, hm⟩ := hmeaning
  have hrun := hm.1
  have hout := hm.2.2.1
  have ticksLe := hm.2.2.2
  subst hout
  let image : t.SelImage := ⟨fn, instrs, asm, env, placement, calls, cost⟩
  let run : t.EntryRun := ⟨entry, sp, retAddr, args, hidden, junk⟩
  have placed : t.SelPlaced image := ⟨hsel, hasm, haligned, ⟨bytes, hpatch, hpiece⟩, hcallees⟩
  -- Lin's run from its entry
  simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
  obtain ⟨lin, hlin, hr⟩ := hrun
  obtain ⟨config, hconfig, hleave⟩ := hr
  cases config with
  | running _ => simp [Lin.Config.leave] at hleave
  | returned last =>
    -- the prologue, from the function's address
    obtain ⟨headed, mach, he⟩ :=
      SelTarget.selectEntry laws patterns (c :=
        ⟨image, run, t.stackNeed placement fn, placement.codeBase, linMem, lin⟩)
        ⟨hsel, Nat.le_add_right _ _, ⟨hentry, hview, hdefined⟩, hlin⟩
    obtain ⟨prologueSteps, entOut⟩ := he
    let site : t.MachineSite :=
      ⟨env, placement, instrs, asm, sp.toNat + t.retBytes - t.stackNeed placement fn,
        sp.toNat + t.retBytes⟩
    obtain ⟨first, machRun⟩ :=
      SelTarget.CodeStepsIn.machine laws (site := site)
        ⟨entOut.codeSteps, placed.placedIn hcode, hentry.running, entOut.agrees.spIn⟩
    have hfirst := machRun.ran
    have withinFirst := machRun.within
    have firstLe := machRun.stepsLe
    have prologueLe := entOut.stepsLe
    rw [show SelTarget.codeAddr placement asm 0 t.wordBits = t.pc entry by
        rw [hentry.pc, SelTarget.codeAddr, laws.offset_zero _ _ hasm, Nat.add_zero],
      laws.withPc_pc] at hfirst withinFirst
    -- the body, from Lin's first instruction
    have pcIs : lin.pc = 0 := (SelTarget.fn_entry_some (c := ⟨_, _, _, _, _, lin⟩) hlin).pc
    obtain ⟨rest, final, compOut⟩ :=
      SelTarget.run_composes laws patterns (c := ⟨image, run, headed, last, out⟩)
        ⟨placed, hentry.stackRoom.1, hleave⟩ linSteps lin _
        ⟨((placed.placedIn hcode).of_kept (SelTarget.MemKept.of_stepN laws first hfirst)).codeIn,
          entOut.agrees.withPc laws (a := ⟨_, _, _, _⟩) _, by
          rw [laws.pc_withPc, pcIs]
          rfl⟩
        hconfig
    exact
      ⟨first + rest, final, by
        rw [SelTarget.stepN_add, hfirst, Option.bind_some]
        exact compOut.ran, compOut.outcome, withinFirst.append hfirst compOut.within,
        fun callCost potential perTick perStep le bounded => by
        have restBound := compOut.stepsLe callCost potential perTick perStep le bounded
        dsimp only [image] at restBound prologueLe
        simp only [Lin.Config.leave, Lin.Config.returned.injEq] at hleave
        have htick : perTick * last.cost ≤ perTick * ticks :=
          Nat.mul_le_mul_left _
            (by
              rw [← hleave] at ticksLe
              exact ticksLe)
        rw [pcIs] at restBound
        have := Nat.mul_le_mul_left 2 prologueLe
        omega⟩

/-- **Selection is correct for every target that proves its laws and patterns.** When the selector
accepts a Lin function and the assembler assembles its instructions, the patched bytes placed in
executable memory realise the function's Lin meaning, with the stack `stackNeed` gives, provided
the symbols its calls name realise theirs. It is `select_correct_within` without the bound on
steps. -/
public theorem select_correct (t : SelTarget) (laws : t.Laws) (patterns : t.Patterns) :
    t.SelectCorrect :=
  (select_correct_within t laws patterns).selectCorrect

end Millipede.Backend
