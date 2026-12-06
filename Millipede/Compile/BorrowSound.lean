module

public import Millipede.Compile.Borrow
public import Millipede.Core.Cost

/-!
# What the borrow checker guarantees

The borrow checker's guarantee is a property of every run of a function that passes the checks,
stated as `Millipede.Borrow.NoAlias.Statement`. Each call the run makes is passed exclusive
references and slices that overlap no other argument passed by reference, and every reference
held in the store points at a cell older than its own. The second half means that a reference
always names a live variable, because a cell is freed only after every younger cell is.

Core's evaluator gives only a run's outcome, so `visits` lists the points of a run, each a term
and the state it is evaluated in, in the order the evaluator reaches them. It follows
`Core.Exp.eval` arm by arm and calls it for the outcome of each part that a later part depends
on, so a run's visits are exactly the terms the evaluator evaluates. A run that gets stuck stops
listing visits at the stuck term.

The inliner and the lowering proof take the statement as their source of disjointness and
liveness. It is not proved yet.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The visits of a run -/

/-- A point of a run: a term and the state it is evaluated in. This is data. -/
structure Visit where
  /-- the term evaluated -/
  exp : Exp
  /-- the state the term is evaluated in -/
  state : State

/-- The visits of `count` iterations of a loop body from counter value `counter`, given the
visits and the outcome of one iteration as functions of the counter's value and the state, as
`Core.Exp.iterate` runs them. A visit may be any record of a point of the run. -/
def visitIterate {α : Type} (visitBody : Nat → State → List α)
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
def visits (ctx : Ctx) : Exp → State → List Visit
  | e@(.atom _), st | e@(.bin ..), st | e@(.checked ..), st | e@(.un ..), st
  | e@(.read _), st | e@(.borrow ..), st | e@(.borrow2 ..), st | e@(.slice ..), st
  | e@(.len _), st | e@(.mk ..), st | e@(.ctor ..), st | e@(.call ..), st
  | e@.brk, st | e@.cont, st | e@(.ret _), st => [⟨e, st⟩]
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
def visitArm (ctx : Ctx) : ExpList → Nat → State → List Visit
  | .nil, _, _ => []
  | .cons arm rest, k, st =>
    match k with
    | 0 => visits ctx arm st
    | k + 1 => visitArm ctx rest k st
end

/-- The visits of a run of a function's body on cells that hold the arguments, from the state
that `Core.Fn.meaning` starts it in. -/
def fnVisits (ctx : Ctx) (f : Fn) (args : List Val) (world : World) : List Visit :=
  match entryCells f.sig.params args 0 with
  | some entry =>
    visits ctx f.body { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
  | none => []

/-! ## Disjoint arguments -/

/-- The places a reference or slice argument passes: the place at a path, or, for a slice, a run
of elements of the array at the path. This is data. -/
structure Span where
  /-- the path of the place, or of the slice's array -/
  path : Path
  /-- for a slice, its first element and its number of elements -/
  run : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The span of an argument value, when it is a reference or a slice. -/
def Span.ofVal : Val → Option Span
  | .ref path => some ⟨path, none⟩
  | .slice array start len => some ⟨array, some (start, len)⟩
  | _ => none

/-- Whether a span has an element at selector `index` below its path; a reference has every
element of the place it names. -/
def Span.hasElem (s : Span) (index : Nat) : Bool :=
  match s.run with
  | none => true
  | some (start, len) => start ≤ index && index < start + len

/-- Whether a span passes anything at all; only an empty slice passes nothing. -/
def Span.nonempty (s : Span) : Bool :=
  match s.run with
  | none => true
  | some (_, len) => 0 < len

/-- Whether two spans whose paths are equal share a place. -/
def Span.meetAtPath (a b : Span) : Bool :=
  match a.run, b.run with
  | some (s, n), some (t, m) => s < t + m && t < s + n
  | _, _ => a.nonempty && b.nonempty

/-- Whether span `b`, whose path extends `a`'s, shares a place with `a`. -/
def Span.meetBelow (a b : Span) : Bool :=
  match b.path.sel.drop a.path.sel.length with
  | [] => a.meetAtPath b
  | index :: _ => a.hasElem index && b.nonempty

/-- Whether two spans share a place. -/
def Span.overlaps (a b : Span) : Bool :=
  a.path.root == b.path.root &&
    ((a.path.sel.isPrefixOf b.path.sel && a.meetBelow b) ||
      (b.path.sel.isPrefixOf a.path.sel && b.meetBelow a))

/-- The spans of a call's arguments passed by reference, each with whether its parameter is
exclusive. -/
def argSpans : List Ty → List Val → List (Span × Bool)
  | ty :: tys, v :: vs =>
    let rest := argSpans tys vs
    if ty.isByRef then
      match Span.ofVal v with
      | some span => (span, ty.isExclusive) :: rest
      | none => rest
    else rest
  | _, _ => []

/-- Whether no exclusive span of a list shares a place with another span of it. -/
def apart : List (Span × Bool) → Bool
  | [] => true
  | (span, exclusive) :: rest =>
    rest.all (fun other => !(exclusive || other.2) || !span.overlaps other.1) && apart rest

/-! ## Live references -/

mutual
/-- Whether every reference and slice a value holds names a cell below level `lvl`. -/
def pointsBelow (lvl : Nat) : Val → Bool
  | .unit | .scalar .. => true
  | .agg elems => allPointBelow lvl elems
  | .enum _ payload => pointsBelow lvl payload
  | .ref target => target.root < lvl
  | .slice array _ _ => array.root < lvl
/-- Whether every reference and slice a list of values holds names a cell below level `lvl`. -/
def allPointBelow (lvl : Nat) : List Val → Bool
  | [] => true
  | v :: vs => pointsBelow lvl v && allPointBelow lvl vs
end

/-- Whether a value holds no reference and no slice. -/
abbrev refFree (v : Val) : Bool := pointsBelow 0 v

/-- Whether every reference and slice in a state's cells names a cell older than the one that
holds it. -/
def pointsDown (st : State) : Bool :=
  (List.range st.cells.length).all fun lvl =>
    match st.cellAt lvl with
    | some v => pointsBelow lvl v
    | none => true

/-! ## The statement -/

/-- Whether a visit keeps the borrow checker's guarantee: its state's references point at older
cells, and when it is a call, the call's exclusive arguments passed by reference overlap no other
argument passed by reference. -/
def Visit.sound (width : Width) (visit : Visit) : Bool :=
  pointsDown visit.state &&
    match visit.exp with
    | .call _ sig args =>
      match args.mapM (Atom.eval width visit.state.cells) with
      | some vals => apart (argSpans sig.params vals)
      | none => true
    | _ => true

/-- What a run of a checked function assumes. This is proof-only evidence. -/
structure Premises (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) :
    Prop where
  /-- the function's types and signature pass the checks -/
  checked : Check.fn ctx.width callable f = .ok ()
  /-- the function's linearity and borrows pass the checks -/
  borrowed : Borrow.fn ctx.width f = .ok ()
  /-- each argument is encoded by its parameter's type, as an extern call would pass it, so it
  is a value of that type and holds no reference -/
  typed : (externParams ctx.width f.sig.params args).isSome
  /-- every function the body calls gives back a result and final values that hold no
  reference -/
  calleesRefFree : ∀ sym ∈ f.body.callees, ∀ passed world r, ctx.env sym passed world = some r →
    refFree r.result ∧ ∀ v ∈ r.finals, refFree v

/-- The borrow checker is sound: in a run of a function that passes the checks, every call is
passed exclusive references and slices that overlap no other argument passed by reference, and
every reference in the store points at a cell older than its own, so at a live variable. -/
def Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) (world : World),
    Premises ctx callable f args → ∀ visit ∈ fnVisits ctx f args world, visit.sound ctx.width

/-- Whether a visit of a `let` that finishes normally gives a value that points below the
`let`'s own cell, so that it holds no reference to the variable the `let` drops. -/
def Visit.letBelow (ctx : Ctx) (visit : Visit) : Prop :=
  ∀ ty bound body w st', visit.exp = .letIn ty bound body →
    visit.exp.eval ctx visit.state = some ⟨.normal w, st'⟩ →
      pointsBelow visit.state.cells.length w = true

end Millipede.Borrow.NoAlias
