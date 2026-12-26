module

public import Millipede.Core.Sem
public import Millipede.Core.Noninterference

/-!
# Constant-time leakage traces for Core

A constant-time leakage trace records the microarchitectural observations of evaluating a Core
term: branch conditions, array and slice index values, `match` tags, `switch` scrutinees, loop
bounds, variable-latency binary operations (`div` and `mod`), and calls (including the public
projection of extern events).

`Exp.leak` computes the trace by structural recursion alongside `Exp.eval`, and `Fn.leak` lifts it
to a function call. `Millipede.Compile.CtSound` proves that any function accepted by
`LabelCheck.ctCheck` produces identical leakage traces on secret-equivalent inputs.
-/

namespace Millipede.Core.Leakage

open Millipede.Core
open Millipede.Core.Noninterference

/-- A single observation in the constant-time leakage trace of a Core evaluation. -/
public inductive LeakEvent where
  /-- a branch condition evaluated by `if` (`true` for `1`, `false` for `0`) -/
  | branch (cond : Bool)
  /-- an array or slice index evaluated in a place access -/
  | index (idx : Nat)
  /-- a `match` scrutinee constructor tag -/
  | matchTag (tag : Nat)
  /-- a `switch` scrutinee value -/
  | switchVal (val : Nat)
  /-- loop bounds `(lo, hi)` -/
  | loopBounds (lo hi : Nat)
  /-- a variable-latency binary operation (`div` or `mod`) with its operands -/
  | varOp (op : BinOp) (lhs rhs : Nat)
  /-- a call to a callee -/
  | call (callee : Callee)
  /-- the public projection of an extern event emitted by an extern call -/
  | extern (ev : ExternCall × Option ExternAnswer)
  deriving Repr, @[expose] DecidableEq

/-- A constant-time leakage trace: the sequence of observations emitted during evaluation. -/
public abbrev LeakTrace := List LeakEvent

/-- Context for computing the constant-time leakage trace of a Core term. This is data. -/
public structure LeakCtx where
  /-- evaluation context -/
  ctx : Ctx
  /-- declared labels for callees, used to project extern events -/
  labels : Callee → Option FnLabels
  /-- leakage trace of each Millipede function symbol -/
  fnLeak : String → List Val → World → Option LeakTrace

end Millipede.Core.Leakage

namespace Millipede.Core

open Millipede.Core.Noninterference
open Millipede.Core.Leakage

/-- The index observations emitted when evaluating a place, in evaluation order. -/
@[expose] public def Place.leak (width : Width) (st : State) : Place → Option LeakTrace
  | .var idx => if idx < st.cells.length then some [] else none
  | .field base _ => base.leak width st
  | .index base a =>
    match base.leak width st, a.evalScalar width st.cells .usize with
    | some l, some i => some (l ++ [.index i])
    | _, _ => none
  | .deref base => base.leak width st

/-- Collect the leakage trace of `count` iterations of a loop body from counter `counter`,
matching `Exp.iterate`. -/
@[expose] public def Exp.iterateLeak
    (step : Nat → State → Option Outcome)
    (leak : Nat → State → Option LeakTrace) :
    Nat → Nat → State → Option LeakTrace
  | 0, _, _ => some []
  | count + 1, counter, st =>
    match step counter st, leak counter st with
    | some ⟨.normal _, st'⟩, some l =>
      (Exp.iterateLeak step leak count (counter + 1) st').map fun rest => l ++ rest
    | some ⟨.cont, st'⟩, some l =>
      (Exp.iterateLeak step leak count (counter + 1) st').map fun rest => l ++ rest
    | some ⟨.brk, _⟩, some l => some l
    | some ⟨.ret _, _⟩, some l => some l
    | _, _ => none

mutual
/-- The constant-time leakage trace of evaluating a Core term in a state, or `none` when
evaluation is stuck. Every arm mirrors `Exp.eval` structurally. -/
@[expose] public def Exp.leak (lctx : LeakCtx) : Exp → State → Option LeakTrace
  | .atom a, st => (a.eval lctx.ctx.width st.cells).map fun _ => []
  | .bin op ty lhs rhs, st =>
    match lhs.evalScalar lctx.ctx.width st.cells ty, rhs.evalScalar lctx.ctx.width st.cells ty with
    | some a, some b =>
      (op.apply lctx.ctx.width ty a b).map fun _ =>
        match op with
        | .div | .mod => [.varOp op a b]
        | _ => []
    | _, _ => none
  | .checked op ty lhs rhs, st =>
    match lhs.evalScalar lctx.ctx.width st.cells ty, rhs.evalScalar lctx.ctx.width st.cells ty with
    | some a, some b => (op.apply lctx.ctx.width ty a b).map fun _ => []
    | _, _ => none
  | .un op ty arg, st =>
    match arg.evalScalar lctx.ctx.width st.cells ty with
    | some a => (op.apply lctx.ctx.width ty a).map fun _ => []
    | none => none
  | .read p, st =>
    match p.resolve lctx.ctx.width st, p.leak lctx.ctx.width st with
    | some path, some pl => (st.get path).map fun _ => pl
    | _, _ => none
  | .borrow _ p, st => (p.resolve lctx.ctx.width st).map fun _ => []
  | .borrow2 p q, st =>
    match p.resolve lctx.ctx.width st, q.resolve lctx.ctx.width st with
    | some pp, some qp => if pp.disjoint qp then some [] else none
    | _, _ => none
  | .slice _ p lo hi, st =>
    match p.resolve lctx.ctx.width st, lo.evalScalar lctx.ctx.width st.cells .usize,
      hi.evalScalar lctx.ctx.width st.cells .usize with
    | some path, some l, some h =>
      match st.get path with
      | some (.agg elems) =>
        if l ≤ h ∧ h ≤ elems.length then some [] else none
      | some (.slice _ _ len) =>
        if l ≤ h ∧ h ≤ len then some [] else none
      | _ => none
    | _, _, _ => none
  | .len p, st =>
    match p.resolve lctx.ctx.width st, p.leak lctx.ctx.width st with
    | some path, some pl =>
      match st.get path with
      | some (.slice _ _ _) | some (.agg _) => some pl
      | _ => none
    | _, _ => none
  | .mk _ args, st => (args.mapM (Atom.eval lctx.ctx.width st.cells)).map fun _ => []
  | .ctor _ _ a, st => (a.eval lctx.ctx.width st.cells).map fun _ => []
  | .call callee sig args, st =>
    match args.mapM (Atom.eval lctx.ctx.width st.cells) with
    | some vals =>
      match st.passArgs sig.params vals with
      | some passed =>
        match lctx.ctx.call callee sig passed st.world with
        | some r =>
          match st.writeBack sig.params vals r.finals with
          | some _ =>
            match callee with
            | .fn sym =>
              (lctx.fnLeak sym passed st.world).map fun tr => .call callee :: tr
            | .externC _ | .syscall _ =>
              match r.world.reverse.head? with
              | some ev => some [.call callee, .extern (publicEvent lctx.labels ev)]
              | none => some [.call callee]
          | none => none
        | none => none
      | none => none
    | none => none
  | .letIn _ bound body, st =>
    match bound.eval lctx.ctx st.tick, bound.leak lctx st.tick with
    | some ⟨.normal v, st'⟩, some lb =>
      (body.leak lctx (st'.push v)).map fun lbody => lb ++ lbody
    | some _, some lb => some lb
    | _, _ => none
  | .assign p rhs, st =>
    match rhs.eval lctx.ctx st.tick, rhs.leak lctx st.tick with
    | some ⟨.normal v, st'⟩, some lr =>
      match p.resolve lctx.ctx.width st', p.leak lctx.ctx.width st' with
      | some path, some lp => (st'.set path v).map fun _ => lr ++ lp
      | _, _ => none
    | some _, some lr => some lr
    | _, _ => none
  | .seq first second, st =>
    match first.eval lctx.ctx st.tick, first.leak lctx st.tick with
    | some ⟨.normal _, st'⟩, some lf =>
      (second.leak lctx st').map fun ls => lf ++ ls
    | some _, some lf => some lf
    | _, _ => none
  | .ite cond thenBranch elseBranch, st =>
    match cond.evalScalar lctx.ctx.width st.cells .bool with
    | some 1 => (thenBranch.leak lctx st.tick).map fun lt => .branch true :: lt
    | some 0 => (elseBranch.leak lctx st.tick).map fun le => .branch false :: le
    | _ => none
  | .matchEnum scrut arms, st =>
    match scrut.resolve lctx.ctx.width st, scrut.leak lctx.ctx.width st with
    | some path, some lp =>
      match st.get path with
      | some (.enum tag payload) =>
        (arms.leakArm lctx tag (st.tick.push payload)).map fun la => lp ++ [.matchTag tag] ++ la
      | _ => none
    | _, _ => none
  | .switch scrut cases arms dflt, st =>
    match scrut.evalNat lctx.ctx.width st.cells with
    | some n =>
      match firstCase cases n with
      | some k => (arms.leakArm lctx k st.tick).map fun la => .switchVal n :: la
      | none => (dflt.leak lctx st.tick).map fun ld => .switchVal n :: ld
    | none => none
  | .loop ty lo hi limit body, st =>
    match lo.evalScalar lctx.ctx.width st.cells ty, hi.evalScalar lctx.ctx.width st.cells ty with
    | some l, some h =>
      if h - l ≤ limit then
        (Exp.iterateLeak
          (fun i s => (body.eval lctx.ctx (s.push (.scalar ty i))).map Outcome.pop)
          (fun i s => body.leak lctx (s.push (.scalar ty i)))
          (h - l) l st.tick).map fun lb => .loopBounds l h :: lb
      else none
    | _, _ => none
  | .brk, _ => some []
  | .cont, _ => some []
  | .ret a, st => (a.eval lctx.ctx.width st.cells).map fun _ => []

/-- The constant-time leakage trace of arm `k` of a list of arms, or `none` when there is no
such arm. -/
@[expose] public def ExpList.leakArm (lctx : LeakCtx) : ExpList → Nat → State → Option LeakTrace
  | .nil, _, _ => none
  | .cons arm rest, k, st =>
    match k with
    | 0 => arm.leak lctx st
    | k + 1 => rest.leakArm lctx k st
end

/-- The constant-time leakage trace of a function call on `args` in `world`, or `none` when
evaluation is stuck. -/
@[expose] public def Fn.leak (lctx : LeakCtx) (f : Fn) (args : List Val)
    (world : World) : Option LeakTrace :=
  match entryCells f.sig.params args 0 with
  | some entry =>
    let start : State :=
      { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
    match f.body.eval lctx.ctx start, f.body.leak lctx start with
    | some out, some tr =>
      match out.signal.result, finalValues out.state f.sig.params 0 with
      | some _, some _ => some tr
      | _, _ => none
    | _, _ => none
  | none => none

end Millipede.Core
