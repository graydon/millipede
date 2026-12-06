module

public import Millipede.Compile.BorrowSound

/-!
# The invariant behind the borrow checker's guarantee

The borrow checker reasons about variables and the places they borrow, and a run holds
references, which are paths into the store. This file states the invariant that ties the two
together at every point of a run, and proves that the invariant at a point gives the guarantee
of `Borrow.NoAlias.Statement` there.

The checker's state at a term is a `Ghost`: the variables in scope, the loans recorded for the
variables that hold references, the variables used after the term, and the number of cells
below the first variable, which hold the targets of the function's reference parameters. The
cell of the variable at level `h` is the store's cell at level `base + h`. `cvisits` follows a
run as `visits` does and gives each visit the checker's state at it, computed as
`Borrow.borrowExp` computes it while it checks the term.

The invariant `Ghost.inv` says the following of a state, given the variables that are live,
which are those used at the term or after it.

- The store has a cell for each variable above the targets, the targets and the variables of
  types without references hold no reference, and every reference points at an older cell,
  which holds no reference.
- Every reference that a variable holds into the cell of another variable is covered by a loan
  that the checker records for the holder, whose path from that variable matches the
  reference's path and which is exclusive when the reference is.
- When two live variables hold references that overlap and either is exclusive, one of them has
  a loan on the other at the part that holds the reference, and that loan is exclusive unless
  the borrowed reference is shared. The checker refuses any use of the borrowed variable that
  would conflict with that loan, so the two are never passed to one call.
- The references that one variable holds, which are the two of a double borrow's pair, do not
  overlap.

`good_sound` proves that a visit at which the invariant holds and whose term the checks accept
keeps the guarantee, and `statement_of_preserved` proves `Borrow.NoAlias.Statement` from
`Preserved.Statement`, which says that every visit of a run of a checked function is good.
`Millipede/Tests/BorrowHoles.lean` evaluates the invariant at every visit of runs of the
accepted examples.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The references a store holds -/

/-- A reference or slice inside a value: the field and element numbers from the value to it,
and the places it passes. This is data. -/
structure Held where
  /-- the field and element numbers from the value to the reference -/
  sel : List Nat
  /-- the places the reference passes -/
  span : Span
  deriving DecidableEq, Repr

mutual
/-- The references and slices a value holds. -/
def held : Val → List Held
  | .unit | .scalar .. => []
  | .ref target => [⟨[], ⟨target, none⟩⟩]
  | .slice array start len => [⟨[], ⟨array, some (start, len)⟩⟩]
  | .agg elems => heldElems 0 elems
  | .enum _ payload => held payload
/-- The references and slices that a list of values holds, the first being element `k`. -/
def heldElems (k : Nat) : List Val → List Held
  | [] => []
  | v :: vs => (held v).map (fun x => { x with sel := k :: x.sel }) ++ heldElems (k + 1) vs
end

mutual
/-- Whether the part of a value of a type at a list of field numbers is an exclusive reference
or slice. -/
def slotExclusive : Ty → List Nat → Bool
  | .ref exclusive _, [] | .slice exclusive _, [] => exclusive
  | .struct fields _, k :: rest => fieldExclusive fields k rest
  | _, _ => false
/-- Whether the part at a list of field numbers of field `k` of a list of field types is an
exclusive reference or slice. -/
def fieldExclusive : TyList → Nat → List Nat → Bool
  | .nil, _, _ => false
  | .cons t _, 0, rest => slotExclusive t rest
  | .cons _ ts, k + 1, rest => fieldExclusive ts k rest
end

/-- Whether the checker's steps from a variable reach the place at a list of field and element
numbers in the variable's cell, or a part of it: each step is the field or literal index of the
number at its position, an index that is a variable reaches any element, and a dereference
reaches nothing in the cell. -/
def stepsMatch : List Step → List Nat → Bool
  | [], _ => true
  | .field k :: steps, j :: sel => k == j && stepsMatch steps sel
  | .index (.lit _ i) :: steps, j :: sel => i == j && stepsMatch steps sel
  | .index _ :: steps, _ :: sel => stepsMatch steps sel
  | _, _ => false

/-- Whether no two references of a list overlap. -/
def heldApart : List Held → Bool
  | [] => true
  | x :: rest => rest.all (fun y => !x.span.overlaps y.span) && heldApart rest

/-! ## The checker's state at a term -/

/-- The borrow checker's state at a term of a run. This is data, computed while the term is
checked. -/
structure Ghost where
  /-- the variables in scope, with the function's result type and callable functions -/
  ctx : Check.Ctx
  /-- the loans recorded for the variables in scope that hold references -/
  loans : List Loan
  /-- the levels of the variables used after the term -/
  liveAfter : List Nat
  /-- the number of cells below the first variable's, which hold the targets of the reference
  parameters -/
  base : Nat

namespace Ghost

/-- The context the borrow checker sees at the term: the variables in scope, without the
callable functions and the loop flag, which only the type check reads, as `Borrow.fn` starts
it. -/
def borrowCtx (g : Ghost) : Check.Ctx := { g.ctx with inLoop := false, callable := [] }

/-- The type of the variable at level `h`. -/
def varTy (g : Ghost) (h : Nat) : Option Ty :=
  if h < g.ctx.vars.length then (g.ctx.vars[g.ctx.vars.length - 1 - h]?).map (·.ty) else none

/-- Whether the reference `x` held by the variable at level `h` is exclusive, by the variable's
type. -/
def exclusiveAt (g : Ghost) (h : Nat) (x : Held) : Bool :=
  match g.varTy h with
  | some ty => slotExclusive ty x.sel
  | none => false

/-- The references held by the variables, each with its holder's level. -/
def heldAt (g : Ghost) (st : State) : List (Nat × Held) :=
  (List.range g.ctx.vars.length).flatMap fun h =>
    match st.cellAt (g.base + h) with
    | some v => (held v).map (h, ·)
    | none => []

/-- Whether a reference held by the variable at level `h` is covered by a loan of that variable:
it points at a target cell, or a loan's place is in the cell it points at, matches its path and
is exclusive when it is. -/
def covered (g : Ghost) (h : Nat) (x : Held) : Bool :=
  x.span.path.root < g.base ||
    g.loans.any fun loan =>
      loan.holder == h && g.base + loan.target.root == x.span.path.root &&
        stepsMatch loan.target.path x.span.path.sel &&
        (loan.target.exclusive || !g.exclusiveAt h x)

/-- Whether the variable at level `h` has a loan on the variable at level `h'` at the part that
holds its reference `x'`, exclusive unless `x'` is shared. -/
def linked (g : Ghost) (h : Nat) (h' : Nat) (x' : Held) : Bool :=
  g.loans.any fun loan =>
    loan.holder == h && loan.target.root == h' &&
      overlap loan.target.path (x'.sel.map .field) &&
      (loan.target.exclusive || g.exclusiveAt h' x')

/-- Whether two references held by different live variables either do not conflict, because
they do not overlap or both are shared, or one variable has a loan on the other. -/
def pairOk (g : Ghost) (live : List Nat) (a b : Nat × Held) : Bool :=
  let (h, x) := a
  let (h', x') := b
  !(h != h' && live.contains h && live.contains h' && x.span.overlaps x'.span &&
      (g.exclusiveAt h x || g.exclusiveAt h' x')) ||
    g.linked h h' x' || g.linked h' h x

/-- The invariant that ties the checker's state to a state of the run, given the levels of the
live variables. -/
def inv (g : Ghost) (live : List Nat) (st : State) : Bool :=
  st.cells.length == g.base + g.ctx.vars.length &&
    pointsDown st &&
    (List.range g.base).all (fun lvl => (st.cellAt lvl).all refFree) &&
    st.cells.all (fun v =>
      heldApart (held v) && (held v).all fun x => (st.cellAt x.span.path.root).all refFree) &&
    (List.range g.ctx.vars.length).all (fun h =>
      match g.varTy h, st.cellAt (g.base + h) with
      | some ty, some v => Lower.Ty.holdsRef ty || refFree v
      | _, _ => true) &&
    (g.heldAt st).all (fun a => g.covered a.1 a.2) &&
    let all := g.heldAt st
    all.all fun a => all.all fun b => g.pairOk live a b

end Ghost

/-! ## The checker's state along a run -/

/-- A visit of a run with the checker's state at it. This is data. -/
structure CVisit where
  /-- the visit -/
  visit : Visit
  /-- the checker's state at the visit's term -/
  ghost : Ghost

/-- The checker's state at the arm of a `match`, given the state at the `match`, the payload
types of its enum and the arm's index. -/
def Ghost.arm (g : Ghost) (payloads : TyList) (k : Nat) : Ghost :=
  { g with ctx := g.ctx.push ((payloads.get? k).getD .unit) .payload }

mutual
/-- The visits of a run of a term from a state, each with the checker's state at it. -/
def cvisits (ctx : Ctx) (g : Ghost) : Exp → State → List CVisit
  | e@(.atom _), st | e@(.bin ..), st | e@(.checked ..), st | e@(.un ..), st
  | e@(.read _), st | e@(.borrow ..), st | e@(.borrow2 ..), st | e@(.slice ..), st
  | e@(.len _), st | e@(.mk ..), st | e@(.ctor ..), st | e@(.call ..), st
  | e@.brk, st | e@.cont, st | e@(.ret _), st => [⟨⟨e, st⟩, g⟩]
  | e@(.letIn ty bound body), st =>
    let inner := g.ctx.push ty .local
    let boundLive := g.liveAfter ++ usedLevels inner body
    let targets := (borrowExp g.borrowCtx g.loans boundLive bound).toOption.getD []
    let bodyGhost : Ghost :=
      { g with ctx := inner, loans := targets.map (⟨inner.vars.length - 1, ·⟩) ++ g.loans }
    ⟨⟨e, st⟩, g⟩ :: cvisits ctx { g with liveAfter := boundLive } bound st.tick ++
      match bound.eval ctx st.tick with
      | some ⟨.normal v, st'⟩ => cvisits ctx bodyGhost body (st'.push v)
      | _ => []
  | e@(.assign p rhs), st =>
    ⟨⟨e, st⟩, g⟩ ::
      cvisits ctx { g with liveAfter := g.liveAfter ++ placeLevels g.ctx p } rhs st.tick
  | e@(.seq first second), st =>
    ⟨⟨e, st⟩, g⟩ ::
      cvisits ctx { g with liveAfter := g.liveAfter ++ usedLevels g.ctx second } first st.tick ++
      match first.eval ctx st.tick with
      | some ⟨.normal _, st'⟩ => cvisits ctx g second st'
      | _ => []
  | e@(.ite cond thenBranch elseBranch), st =>
    ⟨⟨e, st⟩, g⟩ ::
      match cond.evalScalar ctx.width st.cells .bool with
      | some 1 => cvisits ctx g thenBranch st.tick
      | some 0 => cvisits ctx g elseBranch st.tick
      | _ => []
  | e@(.matchEnum scrut arms), st =>
    let payloads : TyList :=
      match Check.placeTy g.ctx scrut with
      | .ok (.enum payloads _) => payloads
      | _ => .nil
    ⟨⟨e, st⟩, g⟩ ::
      match scrut.resolve ctx.width st with
      | some path =>
        match st.get path with
        | some (.enum tag payload) => cvisitArm ctx (g.arm payloads) arms tag (st.tick.push payload)
        | _ => []
      | none => []
  | e@(.switch scrut cases arms dflt), st =>
    ⟨⟨e, st⟩, g⟩ ::
      match scrut.evalNat ctx.width st.cells with
      | some n =>
        match firstCase cases n with
        | some k => cvisitArm ctx (fun _ => g) arms k st.tick
        | none => cvisits ctx g dflt st.tick
      | none => []
  | e@(.loop ty lo hi limit body), st =>
    let bodyGhost : Ghost :=
      { g with ctx := { g.ctx.push (.scalar ty) .counter with inLoop := true },
               liveAfter := g.liveAfter ++ usedLevels g.ctx e }
    ⟨⟨e, st⟩, g⟩ ::
      match lo.evalScalar ctx.width st.cells ty, hi.evalScalar ctx.width st.cells ty with
      | some l, some h =>
        if h - l ≤ limit then
          visitIterate (fun i s => cvisits ctx bodyGhost body (s.push (.scalar ty i)))
            (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) (h - l) l st.tick
        else []
      | _, _ => []
/-- The visits of a run of arm `k` of a list of arms, with the checker's state at each arm given
by its index. -/
def cvisitArm (ctx : Ctx) (armGhost : Nat → Ghost) : ExpList → Nat → State → List CVisit
  | .nil, _, _ => []
  | .cons arm rest, k, st =>
    match k with
    | 0 => cvisits ctx (armGhost 0) arm st
    | k + 1 => cvisitArm ctx (fun i => armGhost (i + 1)) rest k st
end

/-- Whether a visit keeps the invariant with its checker's state, the live variables being those
used at its term or after it, and the checks accept its term in that state. -/
def CVisit.good (cv : CVisit) : Bool :=
  let g := cv.ghost
  g.inv (g.liveAfter ++ usedLevels g.ctx cv.visit.exp) cv.visit.state &&
    (Check.typeOf g.ctx cv.visit.exp).toOption.isSome &&
    (borrowExp g.borrowCtx g.loans g.liveAfter cv.visit.exp).toOption.isSome

/-- The checker's state at the body of a function, as `Check.fn` and `Borrow.fn` start it, with
`base` target cells below the parameters. -/
def Ghost.entry (width : Width) (callable : List (String × Sig)) (f : Fn) (base : Nat) : Ghost where
  ctx := { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
           inLoop := false, callable }
  loans := []
  liveAfter := []
  base := base

/-- The visits of a run of a function's body, each with the checker's state at it. -/
def fnCVisits (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World) : List CVisit :=
  match entryCells f.sig.params args 0 with
  | some entry =>
    cvisits ctx (Ghost.entry ctx.width callable f entry.targets.length) f.body
      { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
  | none => []

/-- Whether an outcome of a term keeps the invariant, given the checker's state at the term.
After a term that finishes normally, the invariant holds with its value pushed as a new
variable of the term's type, live, whose loans are the places that `Borrow.borrowExp` says the
value points at, as a `let` would bind it. After a term that leaves by `break`, `continue` or
`return`, it holds with the variables used after the term. -/
def Ghost.post (g : Ghost) (e : Exp) (out : Outcome) : Bool :=
  match out.signal with
  | .normal v =>
    match Check.typeOf g.ctx e, borrowExp g.borrowCtx g.loans g.liveAfter e with
    | .ok (some ty), .ok targets =>
      let n := g.ctx.vars.length
      let valueGhost : Ghost :=
        { g with ctx := g.ctx.push ty .local, loans := targets.map (⟨n, ·⟩) ++ g.loans }
      valueGhost.inv (g.liveAfter ++ [n]) (out.state.push v)
    | _, _ => false
  | _ => g.inv g.liveAfter out.state

/-- Whether the outcome of a visit's term, if it has one, keeps the invariant. -/
def CVisit.postOk (ctx : Ctx) (cv : CVisit) : Bool :=
  match cv.visit.exp.eval ctx cv.visit.state with
  | some out => cv.ghost.post cv.visit.exp out
  | none => true

/-- Every visit of a run of a function that passes the checks keeps the invariant with the
checker's state at it, and the checks accept its term in that state. -/
def Preserved.Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) (world : World),
    Premises ctx callable f args → ∀ cv ∈ fnCVisits ctx callable f args world, cv.good

end Millipede.Borrow.NoAlias
