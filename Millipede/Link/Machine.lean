module

public import Millipede.Link.Program
public import Millipede.Target.X64.SelRunsIn
public import Millipede.Target.X64.Toolchain

/-!
# Runs of the x86-64 machine

This file holds what the reactor's proof needs of the machine's runs in general. A step adds at
most one event to the world, the event of a system call, and that system call ends the process
exactly when Linux's `exit` or `exit_group` does. `stepN_events` follows from it: from a running
state, the events a run adds are cut at their first event that ends the process, and the run has
ended exactly when one does. So the process ends at the first event that ends it, which is how
the source reactor cuts a call's events.

`starN_of_stepN` turns a run of `X64.stepN` into a run of the machine's semantics, whose steps
carry the events they add. The machine has no entries of C functions here, as `X64.machEnv`
gives it.
-/

@[expose] public section

namespace Millipede.Link

open X64

/-- The events of a step, cut where the process ends: none, or one event that ends the process
exactly when the step leaves the process ended. -/
def StepEvents (exits : ExternCall → Bool) (events : List Event) (next : MachState) : Prop :=
  Reactor.cutAtExit exits events = (events, next.exitStatus.isSome)

/-- A push keeps the world. -/
theorem MachState.pushOpt_world {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) : next.world = state.world := by
  simp only [MachState.pushOpt, bind, Option.bind_eq_some_iff] at hpush
  obtain ⟨_, -, hstored⟩ := hpush
  unfold MachState.storeAt at hstored
  split at hstored
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hstored
    obtain ⟨_, _, rfl⟩ := hstored
    rfl
  · split at hstored
    · cases hstored; rfl
    · cases hstored

/-- A store keeps the world. -/
theorem MachState.storeAt_world {state next : MachState} {count addr : Nat}
    {value : Option (BitVec 64)} (hstore : state.storeAt count addr value = some next) :
    next.world = state.world := by
  unfold MachState.storeAt at hstore
  split at hstore
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hstore
    obtain ⟨_, _, rfl⟩ := hstore
    rfl
  · split at hstore
    · cases hstore; rfl
    · cases hstore

/-- A plain instruction keeps the world. -/
theorem execPlain_world {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) : next.world = state.world := by
  cases instr <;> simp only [execPlain, MachState.store, MachState.pop, MachState.setReg,
    MachState.setRegOpt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hexec
  case div =>
    split at hexec <;> simp only [Option.bind_eq_some_iff] at hexec <;>
      obtain ⟨_, _, _, _, hif⟩ := hexec <;> split at hif <;> cases hif <;> rfl
  all_goals grind [MachState.storeAt_world, MachState.pushOpt_world]

/-- The exits of Linux on x86-64, which the reactor cuts a call's events at. -/
abbrev linuxExits : ExternCall → Bool := X64.linuxToolchain.exits

/-- A step that keeps the world and the exit status adds no event. -/
theorem stepEvents_nil {next : MachState} (running : next.exitStatus = none) :
    StepEvents linuxExits [] next := by
  simp [StepEvents, Reactor.cutAtExit, running]

/-- **A step adds at most one event, which ends the process exactly when the step does.** On a
machine without C entries, a step from a running state either keeps the world and the exit
status, or makes a system call, whose one event ends the process when the call is `exit` or
`exit_group`, and the step then records the exit status. -/
theorem step_events {env : MachEnv} (noC : env.cEntries = []) {state next : MachState}
    (stepped : step env state = some next) :
    state.exitStatus = none ∧
      ∃ events, next.world = state.world ++ events ∧ StepEvents linuxExits events next := by
  unfold step at stepped
  cases running : state.exitStatus with
  | some _ => simp [running] at stepped
  | none =>
  refine ⟨rfl, ?_⟩
  simp only [running, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind,
    Option.bind_eq_some_iff] at stepped
  obtain ⟨decoded, -, executed⟩ := stepped
  generalize decoded.instr = instr at executed
  cases instr with
  | plain instr =>
    by_cases isSyscall : instr = .syscall
    · subst isSyscall
      simp only [exec, bind, Option.bind_eq_some_iff] at executed
      obtain ⟨effect, effectOk, rest⟩ := executed
      split at rest
      · cases rest
      · simp only [pure, Option.some.injEq] at rest
        subst rest
        simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at effectOk
        obtain ⟨number, -, arity, -, args, -, outcome, performed, result, -, rfl⟩ := effectOk
        unfold SyscallSpec.perform at performed
        split at performed
        · cases performed
        · rename_i same
          simp only [List.cons.injEq] at same
          obtain ⟨rfl, rfl⟩ := same
          simp only at performed
          split at performed
          · simp only [Option.some.injEq] at performed
            subst performed
            refine ⟨_, rfl, ?_⟩
            -- the event's number is the number in `rax`, whose exit the step records
            cases hexit : linuxSyscallExits number.toNat <;>
              simp [StepEvents, Reactor.cutAtExit, linuxExits,
                X64.linuxToolchain, hexit]
          · cases performed
    · have plain : exec env state (state.rip + BitVec.ofNat 64 decoded.length) (.plain instr) =
          execPlain state (state.rip + BitVec.ofNat 64 decoded.length) instr := by
        cases instr <;> first | rfl | exact absurd rfl isSyscall
      rw [plain] at executed
      refine ⟨[], by rw [execPlain_world executed, List.append_nil], stepEvents_nil ?_⟩
      rw [execPlain_exitStatus executed, running]
  | jmpRel offset =>
    simp only [exec, pure, Option.some.injEq] at executed
    subst executed
    exact ⟨[], by simp, stepEvents_nil running⟩
  | jccRel cond offset =>
    simp only [exec, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at executed
    obtain ⟨_, -, rfl⟩ := executed
    exact ⟨[], by simp, stepEvents_nil running⟩
  | callRel offset =>
    simp only [exec, noC, List.find?_nil, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at executed
    obtain ⟨pushed, hpush, rfl⟩ := executed
    exact ⟨[], by simp [MachState.pushOpt_world hpush],
      stepEvents_nil (by rw [MachState.pushOpt_exitStatus hpush, running])⟩
  | leaRel dst offset =>
    simp only [exec, pure, Option.some.injEq] at executed
    subst executed
    exact ⟨[], by simp [MachState.setReg], stepEvents_nil running⟩

/-- Events whose cut keeps them all and finds no end are followed by the cut of what comes after
them. -/
theorem cutAtExit_append {exits : ExternCall → Bool} :
    ∀ {first : List Event} (rest : List Event), Reactor.cutAtExit exits first = (first, false) →
      Reactor.cutAtExit exits (first ++ rest) =
        (first ++ (Reactor.cutAtExit exits rest).1, (Reactor.cutAtExit exits rest).2)
  | [], _, _ => rfl
  | event :: first, rest, cut => by
    simp only [Reactor.cutAtExit] at cut ⊢
    split at cut
    · simp at cut
    · rename_i goesOn
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at cut
      simp only [List.cons_append, Reactor.cutAtExit, goesOn, Bool.false_eq_true, ite_false,
        cutAtExit_append rest (Prod.ext cut.1 cut.2)]

/-- **The process ends at the first event that ends it.** On a machine without C entries, a run
from a running state adds events whose cut at the first event that ends the process keeps them
all, and finds such an event exactly when the run has ended. -/
theorem stepN_events {env : MachEnv} (noC : env.cEntries = []) :
    ∀ {steps : Nat} {state last : MachState}, state.exitStatus = none →
      stepN env steps state = some last →
      ∃ events, last.world = state.world ++ events ∧
        Reactor.cutAtExit linuxExits events = (events, last.exitStatus.isSome)
  | 0, state, last, running, ran => by
    simp only [stepN, Option.some.injEq] at ran
    subst ran
    exact ⟨[], by simp, by simp [Reactor.cutAtExit, running]⟩
  | steps + 1, state, last, _, ran => by
    simp only [stepN, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, stepped, rest⟩ := ran
    obtain ⟨-, first, grown, cut⟩ := step_events noC stepped
    cases ended : middle.exitStatus with
    | some status =>
      -- an ended process takes no step, so the run stops at `middle`
      cases steps with
      | zero =>
        simp only [stepN, Option.some.injEq] at rest
        subst rest
        exact ⟨first, grown, cut⟩
      | succ steps =>
        simp [stepN, step, ended] at rest
    | none =>
      obtain ⟨later, grown', cut'⟩ := stepN_events noC ended rest
      have firstCut : Reactor.cutAtExit linuxExits first = (first, false) := by
        simpa [StepEvents, ended] using cut
      refine ⟨first ++ later, by rw [grown', grown, List.append_assoc], ?_⟩
      rw [cutAtExit_append later firstCut, cut']

/-- A run of `X64.stepN` on a machine without C entries is a run of the machine's semantics, whose
trace is the events the run adds. -/
theorem starN_of_stepN {oracle : Oracle} {loaded : Loader.Loaded} :
    ∀ {steps : Nat} {state last : MachState},
      stepN (machEnv oracle loaded) steps state = some last →
      ∃ events, last.world = state.world ++ events ∧
        (machineSemantics oracle loaded).StarN steps state events last
  | 0, state, last, ran => by
    simp only [stepN, Option.some.injEq] at ran
    subst ran
    exact ⟨[], by simp, .refl _⟩
  | steps + 1, state, last, ran => by
    simp only [stepN, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, stepped, rest⟩ := ran
    obtain ⟨-, first, grown, -⟩ := step_events rfl stepped
    obtain ⟨later, grown', run⟩ := starN_of_stepN rest
    exact ⟨first ++ later, by rw [grown', grown, List.append_assoc],
      .step ⟨stepped, grown⟩ run⟩

end Millipede.Link
