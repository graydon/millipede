module

public import Millipede.Backend.SelRuns
public import Millipede.Backend.FixedAsmRuns

/-!
# Counted runs of placed code

A target whose plain instructions each take at most one machine step counts the steps of a piece
of straight code: `RunsIn.machine_le` runs a piece that the placed bytes hold in at most as many
steps as the piece has instructions, where `CodeStepsIn.machine` gives no count. A reactor that
meets a bound on its own instructions needs the count.
-/

namespace Millipede.Backend

namespace SelTarget

/-- The machine runs from `state` to `final` in at most `bound` steps, before each of which the
stack pointer is as at the start, as `Laws.assembledRuns` asks of a step of `stepCode`. -/
@[expose]
public def RunsToIn (t : SelTarget) (env : t.Env) (state final : t.State) (bound : Nat) : Prop :=
  ∃ steps ≤ bound,
    t.stepN env steps state = some final ∧
      ∀ k inner,
        k < steps → t.stepN env k state = some inner → t.regs inner t.sp = t.regs state t.sp

/-- A run counted within two steps is a run. -/
public theorem RunsToIn.runsTo {t : SelTarget} {env : t.Env} {state final : t.State} {bound : Nat}
    (le : bound ≤ 2) (run : t.RunsToIn env state final bound) : t.RunsTo env state final :=
  let ⟨steps, hle, ran, keeps⟩ := run
  ⟨steps, Nat.le_trans hle le, ran, keeps⟩

/-- One machine step is a run of at most one step. -/
public theorem runs_one_le {t : SelTarget} {env : t.Env} {state next : t.State}
    (h : t.step env state = some next) : t.RunsToIn env state next 1 :=
  ⟨1, Nat.le_refl _, by simp [stepN, h], fun k _ hk hrun => by
    obtain rfl : k = 0 := by omega
    simp only [stepN, Option.some.injEq] at hrun
    rw [hrun]⟩

/-- A counted run whose first and last states have the stack pointer in bounds keeps it there,
since the stack pointer of every state before the last is the first's. -/
-- readability-allow: binders (migrated in Wave 1b)
public theorem RunsToIn.within {t : SelTarget} {env : t.Env} {state final : t.State}
    {bound low high : Nat} (run : t.RunsToIn env state final bound) (first : t.SpIn low high state)
    (last : t.SpIn low high final) :
    ∃ steps ≤ bound, t.stepN env steps state = some final ∧ t.SpWithin env state steps low high :=
  let ⟨steps, le, ran, keeps⟩ := run
  ⟨steps, le, ran, SpWithin.of_keeps { ran, keeps, first, last }⟩

/-- A plain instruction at its address takes at most one machine step, to the state `exec` gives at
the address of the next instruction, as it does when each plain instruction of the target is one
machine instruction. -/
@[expose]
public def OneStep (t : SelTarget) : Prop :=
  ∀ env placement instrs asm state pc instr after,
    t.Placed env placement instrs asm (t.mem state) →
      t.exitStatus state = none →
      t.pc state = codeAddr placement asm pc t.wordBits →
      instrs[pc]? = some instr →
      t.ctl instr = .plain →
      t.exec state instr = some after →
      t.RunsToIn env state (t.withPc after (codeAddr placement asm (pc + 1) t.wordBits)) 1

/-- A slice of instructions starting at `start` inside a placed function's instruction list,
together with the initial and final states of its run. This is data. -/
public structure PieceSlice (t : SelTarget) where
  /-- instruction slice being executed -/
  piece : List t.Instr
  /-- starting index of `piece` inside the enclosing instruction list -/
  start : Nat
  /-- machine state before executing `piece` -/
  state : t.State
  /-- machine state after executing `piece` -/
  final : t.State

/-- Preconditions for lowering a non-jumping run of `slice.piece` at `site` to a counted machine
run. This is proof-only evidence. -/
public structure PieceRunReq (t : SelTarget) (site : t.MachineSite) (slice : t.PieceSlice) :
    Prop where
  /-- the slice runs without jumps within `[site.low, site.high]` -/
  run : t.RunsIn site.low site.high slice.piece slice.state slice.final
  /-- the slice sits in `site.instrs` starting at `slice.start` -/
  at_ : PieceAt site.instrs slice.piece slice.start
  /-- the assembled instructions are placed in `slice.state`'s memory -/
  placed : t.Placed site.env site.placement site.instrs site.asm (t.mem slice.state)
  /-- the machine starts in a running state -/
  running : t.exitStatus slice.state = none

/-- Data for one plain-instruction step at the head of a `PieceSlice`. This is data. -/
private structure PieceStepCtx (t : SelTarget) where
  /-- head plain instruction -/
  instr : t.Instr
  /-- remaining instructions after `instr` -/
  rest : List t.Instr
  /-- starting index inside the enclosing instruction list -/
  start : Nat
  /-- state before executing `instr` -/
  curState : t.State
  /-- state immediately after executing `instr` -/
  middle : t.State
  /-- final state after executing `rest` -/
  endState : t.State

/-- Proof-only evidence for the head step of `RunsIn.machine_le`. This is proof-only evidence. -/
private structure PieceStepReq (t : SelTarget) (site : t.MachineSite) (c : PieceStepCtx t) :
    Prop where
  /-- stack pointer at `c.curState` lies in `[site.low, site.high]` -/
  bound : t.SpIn site.low site.high c.curState
  /-- `c.instr` has plain control flow -/
  plain : t.ctl c.instr = .plain
  /-- executing `c.instr` moves `c.curState` to `c.middle` -/
  ran : t.exec c.curState c.instr = some c.middle
  /-- `c.instr :: c.rest` sits at `c.start` inside `site.instrs` -/
  at_ : PieceAt site.instrs (c.instr :: c.rest) c.start
  /-- assembled instructions are placed in `c.curState`'s memory -/
  placed : t.Placed site.env site.placement site.instrs site.asm (t.mem c.curState)
  /-- machine starts in a running state -/
  running : t.exitStatus c.curState = none
  /-- inductive hypothesis for executing `c.rest` from `c.middle` -/
  ih :
    ∀ {start' : Nat},
      PieceAt site.instrs c.rest start' →
        t.Placed site.env site.placement site.instrs site.asm (t.mem c.middle) →
        t.exitStatus c.middle = none →
        ∃ steps ≤ c.rest.length,
          t.stepN site.env steps
                (t.withPc c.middle (codeAddr site.placement site.asm start' t.wordBits)) =
              some
                (t.withPc c.endState
                  (codeAddr site.placement site.asm (start' + c.rest.length) t.wordBits)) ∧
            t.SpWithin site.env
              (t.withPc c.middle (codeAddr site.placement site.asm start' t.wordBits)) steps
              site.low site.high

/-- One inductive step of `RunsIn.machine_le`: execute a single plain instruction at `c.start` and
join it with the counted run of `c.rest`. -/
private theorem runsIn_machine_le_cons {t : SelTarget} (laws : t.Laws) (one : t.OneStep)
    {site : t.MachineSite} {c : PieceStepCtx t} (req : PieceStepReq t site c) :
    ∃ steps ≤ (c.instr :: c.rest).length,
      t.stepN site.env steps
            (t.withPc c.curState (codeAddr site.placement site.asm c.start t.wordBits)) =
          some
            (t.withPc c.endState
              (codeAddr site.placement site.asm (c.start + (c.instr :: c.rest).length)
                t.wordBits)) ∧
        t.SpWithin site.env
          (t.withPc c.curState (codeAddr site.placement site.asm c.start t.wordBits)) steps site.low
          site.high := by
  have split := PieceAt.append (first := [c.instr]) req.at_
  have placedAt :
    t.Placed site.env site.placement site.instrs site.asm
      (t.mem (t.withPc c.curState (codeAddr site.placement site.asm c.start t.wordBits))) := by
    rw [laws.mem_withPc]
    exact req.placed
  have runningAt :
    t.exitStatus (t.withPc c.curState (codeAddr site.placement site.asm c.start t.wordBits)) =
      none := by
    rw [laws.exitStatus_withPc]
    exact req.running
  have execAt :
    t.exec (t.withPc c.curState (codeAddr site.placement site.asm c.start t.wordBits)) c.instr =
      some (t.withPc c.middle (codeAddr site.placement site.asm c.start t.wordBits)) := by
    rw [laws.exec_withPc _ _ _ req.plain, req.ran]
    rfl
  obtain ⟨first, hf⟩ :=
    one site.env site.placement site.instrs site.asm
      (t.withPc c.curState (codeAddr site.placement site.asm c.start t.wordBits)) c.start c.instr _
      placedAt runningAt (laws.pc_withPc _ _) (by simpa using split.1 0 (by simp)) req.plain execAt
  have hle := hf.1
  have hfirst := hf.2.1
  have hinner := hf.2.2
  simp only [laws.withPc_withPc] at hfirst
  have hkept := MemKept.of_stepN laws first hfirst
  rw [laws.mem_withPc, laws.mem_withPc] at hkept
  obtain ⟨count, hr⟩ :=
    req.ih (start' := c.start + 1) (by simpa using split.2)
      (req.placed.of_kept (site := ⟨site.env, site.placement, site.instrs, site.asm⟩) hkept)
      ((laws.exec_exitStatus _ _ _ req.ran).trans req.running)
  have hcount := hr.1
  have hrest := hr.2.1
  have hwithin := hr.2.2
  refine ⟨first + count, ?_, ?_, ?_⟩
  · simp
    omega
  · rw [stepN_add, hfirst, Option.bind_some, List.length_cons,
      show c.start + (c.rest.length + 1) = c.start + 1 + c.rest.length by omega]
    exact hrest
  · exact
      SpWithin.append_keeps laws (c :=
        ⟨site.env, c.curState, _, codeAddr site.placement site.asm c.start t.wordBits, first, count,
          site.low, site.high⟩)
        { bound := req.bound
          firstRan := hfirst
          inner := hinner
          restWithin := hwithin }

/-- A run of a piece without jumps that the placed bytes hold is a run of the machine of at most
as many steps as the piece has instructions, between the addresses of its first instruction and of
the one after its last, keeping the stack pointer in bounds. -/
public theorem RunsIn.machine_le {t : SelTarget} (laws : t.Laws) (one : t.OneStep)
    {site : t.MachineSite} {slice : t.PieceSlice} (req : t.PieceRunReq site slice) :
    ∃ steps ≤ slice.piece.length,
      t.stepN site.env steps
            (t.withPc slice.state (codeAddr site.placement site.asm slice.start t.wordBits)) =
          some
            (t.withPc slice.final
              (codeAddr site.placement site.asm (slice.start + slice.piece.length) t.wordBits)) ∧
        t.SpWithin site.env
          (t.withPc slice.state (codeAddr site.placement site.asm slice.start t.wordBits)) steps
          site.low site.high := by
  have go :
    ∀ {piece : List t.Instr} {state final : t.State},
      t.RunsIn site.low site.high piece state final →
        ∀ {start : Nat},
          PieceAt site.instrs piece start →
            t.Placed site.env site.placement site.instrs site.asm (t.mem state) →
            t.exitStatus state = none →
            ∃ steps ≤ piece.length,
              t.stepN site.env steps
                    (t.withPc state (codeAddr site.placement site.asm start t.wordBits)) =
                  some
                    (t.withPc final
                      (codeAddr site.placement site.asm (start + piece.length) t.wordBits)) ∧
                t.SpWithin site.env
                  (t.withPc state (codeAddr site.placement site.asm start t.wordBits)) steps
                  site.low site.high := by
    intro piece state final run
    induction run with
    | nil _ bound =>
      exact fun _ _ _ =>
        ⟨0, Nat.le_refl _, rfl, SpWithin.zero (bound.of_sp (by rw [laws.regs_withPc]))⟩
    | cons instr rest curState middle endState bound plain ran _
      ih =>
      intro start at_ placed running
      exact
        runsIn_machine_le_cons laws one (c := ⟨instr, rest, start, curState, middle, endState⟩)
          ⟨bound, plain, ran, at_, placed, running, ih⟩
  exact go req.run req.at_ req.placed req.running

end SelTarget

end Millipede.Backend
