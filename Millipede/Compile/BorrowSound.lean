module

public import Millipede.Compile.Borrow
public import Millipede.Core.Cost

/-!
# What the borrow checker guarantees

`Millipede.Borrow.NoAlias.Statement` is the borrow checker's guarantee for every run of a
function that passes the checks: each call is passed exclusive references and slices that
overlap no other argument passed by reference, and every reference in the store points at an
older cell, so at a live variable, because a cell is freed only after every younger one is.

Core's evaluator gives only a run's outcome, so `visits` lists the points of a run, each a term
and the state it is evaluated in, in the order that `Core.Exp.eval` reaches them; a run that gets
stuck stops at the stuck term. The inliner and the lowering proof take the statement as their
source of disjointness and liveness, and `Millipede.Compile.BorrowSoundParts` proves it.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The visits of a run -/

/-- A point of a run: a term and the state it is evaluated in. This is data. -/
public structure Visit where
  /-- the term evaluated -/
  exp : Exp
  /-- the state the term is evaluated in -/
  state : State

/-- The visits of `count` iterations of a loop body from counter value `counter`, given the
visits and the outcome of one iteration, as `Core.Exp.iterate` runs them. -/
@[expose] public def visitIterate {α : Type} (visitBody : Nat → State → List α)
    (body : Nat → State → Option Outcome) : Nat → Nat → State → List α
  | 0, _, _ => []
  | count + 1, counter, st =>
    visitBody counter st ++
      match body counter st with
      | some ⟨.normal _, st'⟩ | some ⟨.cont, st'⟩ =>
        visitIterate visitBody body count (counter + 1) st'
      | _ => []

mutual
/-- The visits of a run of a term from a state, the term's own first. -/
@[expose] public def visits (ctx : Ctx) : Exp → State → List Visit
  | e@(.atom _), st | e@(.bin ..), st | e@(.checked ..), st | e@(.un ..), st | e@(.read _), st |
    e@(.borrow ..), st | e@(.borrow2 ..), st | e@(.slice ..), st | e@(.len _), st | e@(.mk ..), st |
    e@(.ctor ..), st | e@(.call ..), st | e@.brk, st | e@.cont, st | e@(.ret _), st => [⟨e, st⟩]
  | e@(.letIn _ bound body), st =>
    ⟨e, st⟩ :: visits ctx bound st.tick ++
      match bound.eval ctx st.tick with
      | some ⟨.normal v, st'⟩ => visits ctx body (st'.push v)
      | _ => []
  | e@(.assign _ rhs), st => ⟨e, st⟩ :: visits ctx rhs st.tick
  | e@(.seq first second), st =>
    ⟨e, st⟩ :: visits ctx first st.tick ++
      match first.eval ctx st.tick with
      | some ⟨.normal _, st'⟩ => visits ctx second st'
      | _ => []
  | e@(.ite cond thenBranch elseBranch), st =>
    ⟨e, st⟩ ::
      match cond.evalScalar ctx.width st.cells .bool with
      | some 1 => visits ctx thenBranch st.tick
      | some 0 => visits ctx elseBranch st.tick
      | _ => []
  | e@(.matchEnum scrut arms), st =>
    ⟨e, st⟩ ::
      match scrut.resolve ctx.width st with
      | some path =>
        match st.get path with
        | some (.enum tag payload) => visitArm ctx arms tag (st.tick.push payload)
        | _ => []
      | none => []
  | e@(.switch scrut cases arms dflt), st =>
    ⟨e, st⟩ ::
      match scrut.evalNat ctx.width st.cells with
      | some n =>
        match firstCase cases n with
        | some k => visitArm ctx arms k st.tick
        | none => visits ctx dflt st.tick
      | none => []
  | e@(.loop ty lo hi limit body), st =>
    ⟨e, st⟩ ::
      match lo.evalScalar ctx.width st.cells ty, hi.evalScalar ctx.width st.cells ty with
      | some l, some h =>
        if h - l ≤ limit then
          visitIterate (fun i s => visits ctx body (s.push (.scalar ty i)))
            (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) (h - l) l st.tick
        else []
      | _, _ => []
/-- The visits of a run of arm `k` of a list of arms. -/
@[expose] public def visitArm (ctx : Ctx) : ExpList → Nat → State → List Visit
  | .nil, _, _ => []
  | .cons arm rest, k, st =>
    match k with
    | 0 => visits ctx arm st
    | k + 1 => visitArm ctx rest k st
end

/-- The visits of a run of a function's body, from the state `Core.Fn.meaning` starts it in. -/
@[expose] public def fnVisits (ctx : Ctx) (f : Fn) (args : List Val) (world : World) : List Visit :=
  match entryCells f.sig.params args 0 with
  | some entry =>
    visits ctx f.body { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
  | none => []

/-! ## Disjoint arguments -/

/-- The places a reference or slice argument passes: the place at a path, or, for a slice, a run
of elements of the array at the path. This is data. -/
public structure Span where
  /-- the path of the place, or of the slice's array -/
  path : Path
  /-- for a slice, its first element and its number of elements -/
  run : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The span of an argument value, when it is a reference or a slice. -/
@[expose] public def Span.ofVal : Val → Option Span
  | .ref path => some ⟨path, none⟩
  | .slice array start len => some ⟨array, some (start, len)⟩
  | _ => none

/-- Whether a span has an element at selector `index` below its path; a reference has all. -/
@[expose] public def Span.hasElem (s : Span) (index : Nat) : Bool :=
  match s.run with
  | none => true
  | some (start, len) => start ≤ index && index < start + len

/-- Whether a span passes anything at all; only an empty slice passes nothing. -/
@[expose] public def Span.nonempty (s : Span) : Bool :=
  match s.run with
  | none => true
  | some (_, len) => 0 < len

/-- Whether two spans whose paths are equal share a place. -/
@[expose] public def Span.meetAtPath (a b : Span) : Bool :=
  match a.run, b.run with
  | some (s, n), some (t, m) => s < t + m && t < s + n
  | _, _ => a.nonempty && b.nonempty

/-- Whether span `b`, whose path extends `a`'s, shares a place with `a`. -/
@[expose] public def Span.meetBelow (a b : Span) : Bool :=
  match b.path.sel.drop a.path.sel.length with
  | [] => a.meetAtPath b
  | index :: _ => a.hasElem index && b.nonempty

/-- Whether two spans share a place. -/
@[expose] public def Span.overlaps (a b : Span) : Bool :=
  a.path.root == b.path.root &&
    ((a.path.sel.isPrefixOf b.path.sel && a.meetBelow b) ||
      (b.path.sel.isPrefixOf a.path.sel && b.meetBelow a))

/-- The spans of a call's arguments passed by reference, each with whether it is exclusive. -/
@[expose] public def argSpans : List Ty → List Val → List (Span × Bool)
  | ty :: tys, v :: vs =>
    let rest := argSpans tys vs
    if ty.isByRef then
      match Span.ofVal v with
      | some span => (span, ty.isExclusive) :: rest
      | none => rest
    else rest
  | _, _ => []

/-- Whether no exclusive span of a list shares a place with another span of it. -/
@[expose] public def apart : List (Span × Bool) → Bool
  | [] => true
  | (span, exclusive) :: rest =>
    rest.all (fun other => !(exclusive || other.2) || !span.overlaps other.1) && apart rest

/-! ## Live references -/

mutual
/-- Whether every reference and slice a value holds names a cell below level `lvl`. -/
@[expose] public def pointsBelow (lvl : Nat) : Val → Bool
  | .unit | .scalar .. => true
  | .agg elems => allPointBelow lvl elems
  | .enum _ payload => pointsBelow lvl payload
  | .ref target => target.root < lvl
  | .slice array _ _ => array.root < lvl
/-- Whether every reference and slice a list of values holds names a cell below level `lvl`. -/
@[expose] public def allPointBelow (lvl : Nat) : List Val → Bool
  | [] => true
  | v :: vs => pointsBelow lvl v && allPointBelow lvl vs
end

/-- Whether a value holds no reference and no slice. -/
public abbrev refFree (v : Val) : Bool :=
  pointsBelow 0 v

/-- Whether every reference and slice in a state's cells names a cell older than its own. -/
@[expose] public def pointsDown (st : State) : Bool :=
  (List.range st.cells.length).all fun lvl =>
    match st.cellAt lvl with
    | some v => pointsBelow lvl v
    | none => true

/-! ## The statement -/

/-- Whether a visit keeps the borrow checker's guarantee: its state's references point at older
cells, and a call's exclusive arguments passed by reference overlap no other such argument. -/
@[expose] public def Visit.sound (width : Width) (visit : Visit) : Bool :=
  pointsDown visit.state &&
    match visit.exp with
    | .call _ sig args =>
      match args.mapM (Atom.eval width visit.state.cells) with
      | some vals => apart (argSpans sig.params vals)
      | none => true
    | _ => true

/-- What a run of a checked function assumes. This is proof-only evidence. -/
public structure Premises (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) :
    Prop where
  /-- the function's types and signature pass the checks -/
  checked : Check.fn ctx.width callable f = .ok ()
  /-- the function's linearity and borrows pass the checks -/
  borrowed : Borrow.fn ctx.width f = .ok ()
  /-- the arguments hold no reference -/
  args : ∀ v ∈ args, refFree v = true
  /-- every callee gives back values without references when passed values without them -/
  calleesRefFree :
    ∀ sym ∈ f.body.callees,
      ∀ passed world r,
        (∀ v ∈ passed, refFree v = true) →
          ctx.env sym passed world = some r → refFree r.result ∧ ∀ v ∈ r.finals, refFree v

/-- The borrow checker is sound: every visit of a run of a checked function is `Visit.sound`. -/
@[expose] public def Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) (world : World),
    Premises ctx callable f args → ∀ visit ∈ fnVisits ctx f args world, visit.sound ctx.width

/-- Whether a visit that finishes normally gives a value that points below the cells of its
state, so that it holds no reference to a variable that a `let` or a `match` arm drops. -/
@[expose] public def Visit.valueBelow (ctx : Ctx) (visit : Visit) : Prop :=
  ∀ w st',
    visit.exp.eval ctx visit.state = some ⟨.normal w, st'⟩ →
      pointsBelow visit.state.cells.length w = true

end Millipede.Borrow.NoAlias
