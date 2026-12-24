module

public import Millipede.Meta.TwoParty
public meta import Lean

/-!
# Running a monitor over the events of a call

A trace obligation of a protocol says that a monitor, run from the root's state before a call over
the events the call appends, reaches the root's state after it. The events of one path through a
body are a concrete list, its events in order, possibly appended to the events of earlier calls.
`monitor_step` rewrites a run over such a list into the monitor's step on each event in turn, and
unfolds the step of a monitor that is a constant into the function it holds, so that `grind` reads
what is left as a case split over the event's name and the states.

The monitor of one party of a two-party protocol is a projection, `Monitor.project`, of a global
monitor along a port. Its step on an event is the global monitor's run over the messages the port
gives for the event, so `reduceMonitorStep` unfolds the port's definition at the event, and
`monitor_step` pushes the run into the port's branches and steps the global monitor, which is a
constant, on each message. What is left is the global monitor's functions, as for a monitor written
directly.

`reduceMonitorStep` unfolds only the step of a constant monitor, not the constant itself, so a run
that stays folded, such as a run over the events of an earlier call, still matches a callee's
postcondition, which `grind` joins to the rest with `Monitor.run_append`. The automation of
`mp def` runs `monitor_step` on each goal of an effectful function before `grind`, so a contract
that states a monitor's run is proved like any other, once the functions it reads are given to
`grind`, for example with `attribute [local grind =]`.
-/

@[expose] public meta section

namespace Millipede.Meta.MonitorStep

open Lean Meta Simp

/-- The definition of the monitor `m`, unfolded at its head until it is built with `Monitor.mk` or
is a projection, at most `fuel` times. -/
def monitorForm : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, m => do
    let m ← whnfCore m
    if
        m.isAppOfArity ``Millipede.Trace.Monitor.mk 4 ||
          m.isAppOfArity ``Millipede.Trace.Monitor.project 5 then
      return some m
    match ← delta? m with
    | some unfolded =>
      monitorForm fuel unfolded
    | none =>
      return none

/-- The step of a monitor that is a constant, applied to a state and an event, is the function the
constant's definition holds, applied to them. The step of a projection is the global monitor's run
over the messages the port gives, with the port's definition unfolded at the event. -/
dsimproc_decl reduceMonitorStep (Millipede.Trace.Monitor.step _ _ _) := fun e => do
  let_expr Millipede.Trace.Monitor.step _ _ m state event := e | return .continue
  unless m.getAppFn.isConst do
    return .continue
  let some form ← monitorForm 8 m | return .continue
  match_expr form with
  | Millipede.Trace.Monitor.mk _ _ _ step =>
    return .visit (mkApp2 step state event).headBeta
  | Millipede.Trace.Monitor.project _ letter global port role =>
    let atEvent := (mkApp port event).headBeta
    let letters := (← delta? atEvent).getD atEvent
    let messages ←
      mkAppM ``Option.map
          #[←
              mkAppOptM ``List.map
                  #[none, none, mkApp2 (.const ``Millipede.Trace.Role.msg []) letter role],
            letters]
    let run ← mkAppM ``Millipede.Trace.Monitor.run #[global, state]
    return .visit (← mkAppM ``Option.bind #[messages, run])
  | _ =>
    return .continue

/-- `monitor_step` steps every monitor that the goal runs over a list of known events: a run over
`e :: rest` becomes the step on `e` followed by the run over `rest`, a run over `t ++ u` the run
over `t` followed by the run over `u`, and the step of a constant monitor becomes the function its
definition holds. The step of a projection becomes the global monitor's step on each message the
port gives. The facts that every event of such a list meets a property become one fact per
event. -/
macro "monitor_step" : tactic =>
  `(tactic|
    simp only [Millipede.Trace.Monitor.run_cons, Millipede.Trace.Monitor.run_nil,
      Millipede.Trace.Monitor.run_append, Option.bind_some, Option.bind_none, Option.bind_fun_some,
      Option.map_some, Option.map_none, List.map_cons, List.map_nil, Millipede.Trace.Role.msg,
      Millipede.Trace.option_map_ite, Millipede.Trace.option_bind_ite, Millipede.Trace.always_cons,
      Millipede.Trace.always_nil, Millipede.Trace.always_append, List.cons_append, List.nil_append,
      and_true, Millipede.Meta.MonitorStep.reduceMonitorStep])

end Millipede.Meta.MonitorStep
