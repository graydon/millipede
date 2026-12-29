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

/-- **A run of a piece without jumps that the placed bytes hold is a run of the machine of at
most as many steps as the piece has instructions**, between the addresses of its first
instruction and of the one after its last, keeping the stack pointer in bounds. -/
-- readability-allow: binders (migrated in Wave 1b)
public theorem RunsIn.machine_le {t : SelTarget} (laws : t.Laws) (one : t.OneStep) {env : t.Env}
    {placement : Placement} {instrs : List t.Instr} {asm : AsmOut} {low high : Nat}
    {piece : List t.Instr} {state final : t.State} (run : t.RunsIn low high piece state final) :
    ∀ {start : Nat},
      PieceAt instrs piece start →
        t.Placed env placement instrs asm (t.mem state) →
        t.exitStatus state = none →
        ∃ steps ≤ piece.length,
          t.stepN env steps (t.withPc state (codeAddr placement asm start t.wordBits)) =
              some (t.withPc final (codeAddr placement asm (start + piece.length) t.wordBits)) ∧
            t.SpWithin env (t.withPc state (codeAddr placement asm start t.wordBits)) steps low
              high := by
  induction run with
  | nil _ bound =>
    exact fun _ _ _ =>
      ⟨0, Nat.le_refl _, rfl, SpWithin.zero (bound.of_sp (by rw [laws.regs_withPc]))⟩
  | cons instr rest curState middle endState bound plain ran _
    ih =>
    intro start at_ placed running
    have split := PieceAt.append (first := [instr]) at_
    have placedAt :
      t.Placed env placement instrs asm
        (t.mem (t.withPc curState (codeAddr placement asm start t.wordBits))) := by
      rw [laws.mem_withPc]
      exact placed
    have runningAt :
      t.exitStatus (t.withPc curState (codeAddr placement asm start t.wordBits)) = none := by
      rw [laws.exitStatus_withPc]
      exact running
    have execAt :
      t.exec (t.withPc curState (codeAddr placement asm start t.wordBits)) instr =
        some (t.withPc middle (codeAddr placement asm start t.wordBits)) := by
      rw [laws.exec_withPc _ _ _ plain, ran]
      rfl
    obtain ⟨first, hf⟩ :=
      one env placement instrs asm (t.withPc curState (codeAddr placement asm start t.wordBits))
        start instr _ placedAt runningAt (laws.pc_withPc _ _) (by simpa using split.1 0 (by simp))
        plain execAt
    have hle := hf.1
    have hfirst := hf.2.1
    have hinner := hf.2.2
    simp only [laws.withPc_withPc] at hfirst
    have hkept := MemKept.of_stepN laws first hfirst
    rw [laws.mem_withPc, laws.mem_withPc] at hkept
    obtain ⟨count, hr⟩ :=
      ih (start := start + 1) (by simpa using split.2) (placed.of_kept hkept)
        ((laws.exec_exitStatus _ _ _ ran).trans running)
    have hcount := hr.1
    have hrest := hr.2.1
    have hwithin := hr.2.2
    refine ⟨first + count, ?_, ?_, ?_⟩
    · simp
      omega
    · rw [stepN_add, hfirst, Option.bind_some, List.length_cons,
        show start + (rest.length + 1) = start + 1 + rest.length by omega]
      exact hrest
    · exact
        SpWithin.append_keeps laws (c :=
          ⟨env, curState, _, codeAddr placement asm start t.wordBits, first, count, low, high⟩)
          { bound
            firstRan := hfirst
            inner := hinner
            restWithin := hwithin }

end SelTarget

end Millipede.Backend
