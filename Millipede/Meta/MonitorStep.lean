module

public import Millipede.Meta.Trace
public meta import Lean

/-!
# Running a monitor over the events of a call

A trace obligation of a protocol says that a monitor, run from the root's state before a call over
the events the call appends, reaches the root's state after it. The events of one path through a
body are a concrete list, its events in order, possibly appended to the events of earlier calls.
`monitor_step` rewrites a run over such a list into the monitor's step on each event in turn, and
unfolds the step of a monitor that is a constant into the function it holds, so that `grind` reads
what is left as a case split over the event's name and the states.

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

/-- The step of a monitor that is a constant, applied to a state and an event, is the function the
constant's definition holds, applied to them. -/
dsimproc_decl reduceMonitorStep (Millipede.Trace.Monitor.step _ _ _) := fun e => do
  let_expr Millipede.Trace.Monitor.step _ m state event := e | return .continue
  unless m.getAppFn.isConst do return .continue
  let some unfolded ← delta? m | return .continue
  let unfolded ← whnfCore unfolded
  let_expr Millipede.Trace.Monitor.mk _ _ step := unfolded | return .continue
  return .visit (mkApp2 step state event).headBeta

/-- `monitor_step` steps every monitor that the goal runs over a list of known events: a run over
`e :: rest` becomes the step on `e` followed by the run over `rest`, a run over `t ++ u` the run
over `t` followed by the run over `u`, and the step of a constant monitor becomes the function its
definition holds. The facts that every event of such a list meets a property become one fact per
event. -/
macro "monitor_step" : tactic => `(tactic| simp only [Millipede.Trace.Monitor.run_cons,
  Millipede.Trace.Monitor.run_nil, Millipede.Trace.Monitor.run_append, Option.bind_some,
  Option.bind_none, Millipede.Trace.always_cons, Millipede.Trace.always_nil,
  Millipede.Trace.always_append, List.cons_append, List.nil_append, and_true,
  Millipede.Meta.MonitorStep.reduceMonitorStep])

end Millipede.Meta.MonitorStep
