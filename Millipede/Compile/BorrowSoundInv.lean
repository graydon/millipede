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

- The store has a cell for each variable above the targets, the targets hold no reference, and
  every reference points at an older cell, which holds no reference.
- Each variable's cell has the shape of its type, `shapeOk`: a variable of a reference, a slice
  or a pair of exclusive references to values without references holds a reference, a slice or
  two references, and a variable of any other type holds none.
- Every loan's holder is a variable in scope, and the place it borrows is rooted at a variable
  no younger than the holder.
- Every reference that a variable holds into the cell of another variable is covered by a loan
  that the checker records for the holder, whose path from that variable matches the
  reference's path and which is exclusive when the reference is.
- When two live variables hold references that touch, `Span.touches`, which references that
  overlap do, and either is exclusive, one of them has a loan on the other whose steps reach its
  own reference through the other's, `reachesVia`, and that loan is exclusive unless both
  references are shared. The checker refuses any use of the borrowed variable that would
  conflict with that loan, so the two are never passed to one call.
- The references that one variable holds, which are the two of a double borrow's pair, do not
  touch.

The invariant holds of the states a run reaches and refuses some that no run reaches, which is
what lets each term be proved to keep it on its own. `Millipede/Tests/BorrowHoles.lean` shows
states that a weaker invariant admits and at which a borrow, a read, an enum `match` or a `let`
would break it.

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

/-! ## Spans that may touch -/

/-- Whether two spans whose paths are equal may share a place: two runs that intersect, or any
span and a reference, which passes the whole place. Unlike `Span.meetAtPath`, an empty run
counts as the place it starts at, so that a span that touches a run inside a reference touches
the reference. -/
def Span.touchAtPath (a b : Span) : Bool :=
  match a.run, b.run with
  | some (s, n), some (t, m) => s < t + m && t < s + n
  | _, _ => true

/-- Whether span `b`, whose path extends `a`'s, may share a place with `a`. -/
def Span.touchBelow (a b : Span) : Bool :=
  match b.path.sel.drop a.path.sel.length with
  | [] => a.touchAtPath b
  | index :: _ => a.hasElem index

/-- Whether two spans may share a place, which `Span.overlaps` implies. The invariant asks two
references that touch to be linked, so that a new reference inside one of them is linked to
every reference that touches it. -/
def Span.touches (a b : Span) : Bool :=
  a.path.root == b.path.root &&
    ((a.path.sel.isPrefixOf b.path.sel && a.touchBelow b) ||
      (b.path.sel.isPrefixOf a.path.sel && b.touchBelow a))

/-- Whether no two references of a list touch. -/
def heldApart : List Held → Bool
  | [] => true
  | x :: rest => rest.all (fun y => !x.span.touches y.span) && heldApart rest

/-! ## The shapes of variables -/

/-- The target types of a pair of exclusive references, the type of a double borrow, given a
structure's fields and whether it is declared linear. -/
def refPair : TyList → Bool → Option (Ty × Ty)
  | .cons (.ref true a) (.cons (.ref true b) .nil), false => some (a, b)
  | _, _ => none

/-- Whether a value has the shape that a variable's type allows. A reference, a slice or a pair
of exclusive references to values without references holds a reference, a slice or a pair of
references, and a value of any other type holds no reference, because the checks give no
variable a type that holds a reference in another way. -/
def shapeOk : Ty → Val → Bool
  | .ref _ t, v => !Lower.Ty.holdsRef t && (match v with | .ref _ => true | _ => false)
  | .slice _ t, v => !Lower.Ty.holdsRef t && (match v with | .slice .. => true | _ => false)
  | .struct fields linear, v =>
    match refPair fields linear with
    | some (a, b) => !Lower.Ty.holdsRef a && !Lower.Ty.holdsRef b &&
        (match v with | .agg [.ref _, .ref _] => true | _ => false)
    | none => !Lower.Ty.holdsRef (.struct fields linear) && refFree v
  | t@.unit, v | t@(.scalar _), v | t@(.arr ..), v | t@(.enum ..), v | t@(.slots ..), v =>
    !Lower.Ty.holdsRef t && refFree v

/-! ## Where a loan reaches -/

/-- The checker's steps after the steps `sel.map .field` that select a slot of a variable's
cell, if they start with them, and no steps if they stop above the slot, so that they reach the
whole slot. -/
def afterSlot : List Nat → List Step → Option (List Step)
  | [], steps => some steps
  | _ :: _, [] => some []
  | k :: sel, .field j :: steps => if k == j then afterSlot sel steps else none
  | _ :: _, _ :: _ => none

/-- Whether an index atom may select element `j` of a slice whose first element is `start`: a
literal selects one element, and a variable any. -/
def indexMay (a : Atom) (start j : Nat) : Bool :=
  match a with
  | .lit _ i => j == start + i
  | _ => true

/-- Whether a loan's steps, from the variable that holds the reference `via`, reach the
reference place `path`. The steps select `via`'s slot in the variable's cell, and then either
stop there, so the loan holds a copy of `via` and every place under it, or go on through `via`,
by a dereference of a reference or an index into a slice, and match the rest of `path`'s
selectors. -/
def reachesVia (via : Held) (steps : List Step) (path : Path) : Bool :=
  let base := via.span.path
  path.root == base.root && base.sel.isPrefixOf path.sel &&
    match afterSlot via.sel steps, via.span.run, path.sel.drop base.sel.length with
    | some [], _, _ => true
    | some (.deref :: rest), none, sel => stepsMatch rest sel
    | some (.index a :: rest), some (start, _), j :: sel => indexMay a start j && stepsMatch rest sel
    | _, _, _ => false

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

/-- Whether the variable at level `h` has a loan on the variable at level `h'` that reaches its
reference `x` through the reference `x'` of `h'`, exclusive when `x` is exclusive and unless `x'`
is shared. -/
def linked (g : Ghost) (h h' : Nat) (x x' : Held) : Bool :=
  g.loans.any fun loan =>
    loan.holder == h && loan.target.root == h' &&
      reachesVia x' loan.target.path x.span.path &&
      (loan.target.exclusive || !g.exclusiveAt h x) &&
      (loan.target.exclusive || g.exclusiveAt h' x')

/-- Whether two references held by different live variables either do not conflict, because
they do not overlap or both are shared, or one variable has a loan on the other. -/
def pairOk (g : Ghost) (live : List Nat) (a b : Nat × Held) : Bool :=
  let (h, x) := a
  let (h', x') := b
  !(h != h' && live.contains h && live.contains h' && x.span.touches x'.span &&
      (g.exclusiveAt h x || g.exclusiveAt h' x')) ||
    g.linked h h' x x' || g.linked h' h x' x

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
      | some ty, some v => shapeOk ty v
      | _, _ => true) &&
    g.loans.all (fun l => l.holder < g.ctx.vars.length && l.target.root ≤ l.holder) &&
    (g.heldAt st).all (fun a => g.covered a.1 a.2) &&
    let all := g.heldAt st
    all.all fun a => all.all fun b => g.pairOk live a b

/-- The invariant `Ghost.inv`, one field per conjunct, which the proofs read by name. This is
proof-only evidence. -/
structure Inv (g : Ghost) (live : List Nat) (st : State) : Prop where
  /-- the store has a cell for each target and each variable -/
  len : st.cells.length = g.base + g.ctx.vars.length
  /-- every reference points at an older cell -/
  down : pointsDown st = true
  /-- the target cells hold no reference -/
  targets : ∀ lvl, lvl < g.base → (st.cellAt lvl).all refFree = true
  /-- the references of one cell are apart, and each points at a cell without references -/
  cells : ∀ v ∈ st.cells, heldApart (held v) = true ∧
    ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true
  /-- each variable's cell has the shape of its type -/
  shapes : ∀ h ty v, g.varTy h = some ty → st.cellAt (g.base + h) = some v → shapeOk ty v = true
  /-- every loan's holder is in scope, and its place's root is no younger than the holder -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder
  /-- every reference a variable holds is covered by its loans -/
  covered : ∀ a ∈ g.heldAt st, g.covered a.1 a.2 = true
  /-- no two references of live variables conflict without a loan -/
  pairs : ∀ a ∈ g.heldAt st, ∀ b ∈ g.heldAt st, g.pairOk live a b = true

theorem varTy_lt {g : Ghost} {h : Nat} {ty : Ty} (hty : g.varTy h = some ty) :
    h < g.ctx.vars.length := by
  unfold varTy at hty
  split at hty
  · assumption
  · cases hty

theorem inv_iff {g : Ghost} {live : List Nat} {st : State} : g.inv live st = true ↔ g.Inv live st := by
  simp only [inv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hlen, hdown⟩, htargets⟩, hcells⟩, hshapes⟩, hscope⟩, hcover⟩, hpairs⟩
    refine ⟨hlen, hdown, htargets, hcells, fun h ty v hty hv => ?_, hscope, hcover, hpairs⟩
    have := hshapes h (varTy_lt hty)
    rw [hty, hv] at this
    exact this
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨h.len, h.down⟩, h.targets⟩, h.cells⟩, fun lvl _ => ?_⟩, h.scope⟩, h.covered⟩,
      h.pairs⟩
    cases hty : g.varTy lvl <;> cases hv : st.cellAt (g.base + lvl) <;> simp only
    exact h.shapes _ _ _ hty hv

/-- The invariant depends on the checker's state only through its variables, loans and base. -/
theorem Inv.congr {g g' : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    (hvars : g'.ctx.vars = g.ctx.vars) (hloans : g'.loans = g.loans) (hbase : g'.base = g.base) :
    g'.Inv live st := by
  obtain ⟨⟨w, vars, r, l, c⟩, loans, la, base⟩ := g
  obtain ⟨⟨w', vars', r', l', c'⟩, loans', la', base'⟩ := g'
  simp only at hvars hloans hbase
  subst hvars hloans hbase
  exact ⟨h.len, h.down, h.targets, h.cells, h.shapes, h.scope, h.covered, h.pairs⟩

/-- The invariant depends on a state only through its cells. -/
theorem Inv.ofCells {g : Ghost} {live : List Nat} {st st' : State} (h : g.Inv live st)
    (hcells : st'.cells = st.cells) : g.Inv live st' := by
  obtain ⟨cells, world, steps⟩ := st
  obtain ⟨cells', world', steps'⟩ := st'
  simp only at hcells
  subst hcells
  exact ⟨h.len, h.down, h.targets, h.cells, h.shapes, h.scope, h.covered, h.pairs⟩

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
