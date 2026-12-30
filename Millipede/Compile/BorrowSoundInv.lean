module

public import Millipede.Compile.BorrowSound

/-!
# The invariant behind the borrow checker's guarantee

The checker's state at a term is a `Ghost`: the variables in scope, the loans of the variables
that hold references, the variables used after the term, and the number of cells below the first
variable, which hold the targets of the reference parameters; the variable at level `h` lives in
cell `base + h`. `cvisits` follows a run as `visits` does and gives each visit the checker's
state at it, as `Borrow.borrowExp` computes it.

The invariant `Ghost.inv`, given the live variables (those used at the term or after it), says:

- the store has a cell for each variable above the targets, the targets hold no reference, and
  every reference points at an older cell, which holds no reference;
- each variable's cell has the shape of its type, `shapeOk`;
- every loan's holder is in scope, and the place it borrows is rooted no younger than it;
- every reference a variable holds into another's cell is covered by a loan of the holder whose
  path matches the reference's and which is exclusive when the reference is;
- when two live variables hold references that touch, `Span.touches`, and either is exclusive,
  one has a loan on the other that reaches its reference through the other's, `reachesVia`, so
  the checker refuses passing both to one call;
- the references that one variable holds do not touch.

The invariant refuses some states that no run reaches, which lets each term be proved to keep it
on its own. `Millipede/Tests/BorrowHoles.lean` shows states that a weaker invariant admits and
evaluates the invariant along runs of the accepted examples. `good_sound` and
`statement_of_preserved` prove the guarantee from it.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## The references a store holds -/

/-- A reference or slice inside a value: the selectors to it and its span. This is data. -/
public structure Held where
  /-- the field and element numbers from the value to the reference -/
  sel : List Nat
  /-- the places the reference passes -/
  span : Span
  deriving DecidableEq, Repr

mutual
/-- The references and slices a value holds. -/
@[expose]
public def held : Val → List Held
  | .unit | .scalar .. => []
  | .ref target => [⟨[], ⟨target, none⟩⟩]
  | .slice array start len => [⟨[], ⟨array, some (start, len)⟩⟩]
  | .agg elems => heldElems 0 elems
  | .enum _ payload => held payload
/-- The references and slices that a list of values holds, the first being element `k`. -/
public def heldElems (k : Nat) : List Val → List Held
  | [] => []
  | v :: vs => (held v).map (fun x => { x with sel := k :: x.sel }) ++ heldElems (k + 1) vs
end

mutual
/-- Whether the part at a list of field numbers of a value of a type is an exclusive reference. -/
@[expose]
public def slotExclusive : Ty → List Nat → Bool
  | .ref exclusive _, [] | .slice exclusive _, [] => exclusive
  | .struct fields _, k :: rest => fieldExclusive fields k rest
  | _, _ => false
/-- `slotExclusive` of field `k` of a list of field types. -/
public def fieldExclusive : TyList → Nat → List Nat → Bool
  | .nil, _, _ => false
  | .cons t _, 0, rest => slotExclusive t rest
  | .cons _ ts, k + 1, rest => fieldExclusive ts k rest
end

/-- Whether the checker's steps from a variable reach the place at a list of field and element
numbers in its cell, or a part of it: an index variable reaches any element, and a dereference
nothing in the cell. -/
@[expose]
public def stepsMatch : List Step → List Nat → Bool
  | [], _ => true
  | .field k :: steps, j :: sel => k == j && stepsMatch steps sel
  | .index (.lit _ i) :: steps, j :: sel => i == j && stepsMatch steps sel
  | .index _ :: steps, _ :: sel => stepsMatch steps sel
  | _, _ => false

/-! ## Spans that may touch -/

/-- Whether two spans whose paths are equal may share a place: two runs that intersect, or any
span and a reference. Unlike `Span.meetAtPath`, an empty run counts as its first place. -/
@[expose]
public def Span.touchAtPath (a b : Span) : Bool :=
  match a.run, b.run with
  | some (s, n), some (t, m) => s < t + m && t < s + n
  | _, _ => true

/-- Whether span `b`, whose path extends `a`'s, may share a place with `a`. -/
@[expose]
public def Span.touchBelow (a b : Span) : Bool :=
  match b.path.sel.drop a.path.sel.length with
  | [] => a.touchAtPath b
  | index :: _ => a.hasElem index

/-- Whether two spans may share a place, which `Span.overlaps` implies. -/
@[expose]
public def Span.touches (a b : Span) : Bool :=
  a.path.root == b.path.root &&
    ((a.path.sel.isPrefixOf b.path.sel && a.touchBelow b) ||
      (b.path.sel.isPrefixOf a.path.sel && b.touchBelow a))

/-- Whether no two references of a list touch. -/
@[expose]
public def heldApart : List Held → Bool
  | [] => true
  | x :: rest => rest.all (fun y => !x.span.touches y.span) && heldApart rest

/-! ## The shapes of variables -/

/-- The target types of a double borrow's pair of exclusive references, given a structure type. -/
@[expose]
public def refPair : TyList → Bool → Option (Ty × Ty)
  | .cons (.ref true a) (.cons (.ref true b) .nil), false => some (a, b)
  | _, _ => none

/-- Whether a value has the shape that a variable's type allows: a reference, a slice or a pair
of exclusive references to values without references holds one or two references, and a value
of any other type holds none, because the checks give no variable such a type. -/
@[expose]
public def shapeOk : Ty → Val → Bool
  | .ref _ t, v =>
    !Lower.Ty.holdsRef t &&
      (match v with
      | .ref _ => true
      | _ => false)
  | .slice _ t, v =>
    !Lower.Ty.holdsRef t &&
      (match v with
      | .slice .. => true
      | _ => false)
  | .struct fields linear, v =>
    match refPair fields linear with
    | some (a, b) =>
      !Lower.Ty.holdsRef a && !Lower.Ty.holdsRef b &&
        (match v with
        | .agg [.ref _, .ref _] => true
        | _ => false)
    | none => !Lower.Ty.holdsRef (.struct fields linear) && refFree v
  | t@.unit, v | t@(.scalar _), v | t@(.arr ..), v | t@(.enum ..), v | t@(.slots ..), v =>
    !Lower.Ty.holdsRef t && refFree v

/-! ## Where a loan reaches -/

/-- The checker's steps after the steps `sel.map .field` that select a slot of a variable's
cell, if they start with them, and no steps if they stop above the slot, so that they reach the
whole slot. -/
@[expose]
public def afterSlot : List Nat → List Step → Option (List Step)
  | [], steps => some steps
  | _ :: _, [] => some []
  | k :: sel, .field j :: steps => if k == j then afterSlot sel steps else none
  | _ :: _, _ :: _ => none

/-- Whether an index atom may select element `j` of a slice that starts at element `start`. -/
@[expose]
public def indexMay (a : Atom) (start j : Nat) : Bool :=
  match a with
  | .lit _ i => j == start + i
  | _ => true

/-- Whether a loan's steps, from the variable that holds the reference `via`, reach the
reference place `path`: they select `via`'s slot and either stop there, covering every place
under `via`, or go on through it by a dereference or an index and match the rest of `path`. -/
@[expose]
public def reachesVia (via : Held) (steps : List Step) (path : Path) : Bool :=
  let base := via.span.path
  path.root == base.root && base.sel.isPrefixOf path.sel &&
    match afterSlot via.sel steps, via.span.run, path.sel.drop base.sel.length with
    | some [], _, _ => true
    | some (.deref :: rest), none, sel => stepsMatch rest sel
    | some (.index a :: rest), some (start, _), j :: sel =>
      indexMay a start j && stepsMatch rest sel
    | _, _, _ => false

/-! ## The checker's state at a term -/

/-- The borrow checker's state at a term of a run. This is data, computed while checking it. -/
public structure Ghost where
  /-- the variables in scope, with the function's result type and callable functions -/
  ctx : Check.Ctx
  /-- the loans recorded for the variables in scope that hold references -/
  loans : List Loan
  /-- the levels of the variables used after the term -/
  liveAfter : List Nat
  /-- the number of cells below the first variable's, which hold the reference targets -/
  base : Nat

namespace Ghost

/-- The context the borrow checker sees at the term, without the callable functions and the
loop flag, which only the type check reads, as `Borrow.fn` starts it. -/
@[expose]
public def borrowCtx (g : Ghost) : Check.Ctx :=
  { g.ctx with
    inLoop := false, callable := [] }

/-- The type of the variable at level `h`. -/
@[expose]
public def varTy (g : Ghost) (h : Nat) : Option Ty :=
  if h < g.ctx.vars.length then (g.ctx.vars[g.ctx.vars.length - 1 - h]?).map (·.ty) else none

/-- Whether the reference `x` held by the variable at level `h` is exclusive, by its type. -/
@[expose]
public def exclusiveAt (g : Ghost) (h : Nat) (x : Held) : Bool :=
  match g.varTy h with
  | some ty => slotExclusive ty x.sel
  | none => false

/-- The references held by the variables, each with its holder's level. -/
@[expose]
public def heldAt (g : Ghost) (st : State) : List (Nat × Held) :=
  (List.range g.ctx.vars.length).flatMap fun h =>
    match st.cellAt (g.base + h) with
    | some v => (held v).map (h, ·)
    | none => []

/-- Whether a reference held by the variable at level `h` is covered by a loan of that variable:
it points at a target cell, or a loan's place is in the cell it points at, matches its path and
is exclusive when it is. -/
@[expose]
public def covered (g : Ghost) (h : Nat) (x : Held) : Bool :=
  x.span.path.root < g.base ||
    g.loans.any fun loan =>
      loan.holder == h && g.base + loan.target.root == x.span.path.root &&
        stepsMatch loan.target.path x.span.path.sel &&
        (loan.target.exclusive || !g.exclusiveAt h x)

/-- Whether the variable at level `h` has a loan on the variable at level `h'` that reaches its
reference `x` through the reference `x'` of `h'`, exclusive when `x` is exclusive and unless `x'`
is shared. -/
@[expose]
public def linked (g : Ghost) (h h' : Nat) (x x' : Held) : Bool :=
  g.loans.any fun loan =>
    loan.holder == h && loan.target.root == h' && reachesVia x' loan.target.path x.span.path &&
      (loan.target.exclusive || !g.exclusiveAt h x) &&
      (loan.target.exclusive || g.exclusiveAt h' x')

/-- Proof-only evidence that a loan in `g.loans` covers the reference `x` held by variable `h`. -/
public structure CoverLoan (g : Ghost) (h : Nat) (x : Held) (loan : Loan) : Prop where
  /-- the loan belongs to variable `h` -/
  holder : loan.holder = h
  /-- the loan's target root is the cell that `x` points into -/
  root : g.base + loan.target.root = x.span.path.root
  /-- the loan's path steps match the selectors of `x` -/
  steps : stepsMatch loan.target.path x.span.path.sel = true
  /-- the loan is exclusive whenever `x` is exclusive -/
  exclusive : loan.target.exclusive = true ∨ g.exclusiveAt h x = false

/-- Proof-only evidence that a loan in `g.loans` links variable `h`'s reference `x` to variable
`h'`'s reference `x'`. -/
public structure LinkLoan (g : Ghost) (h h' : Nat) (x x' : Held) (loan : Loan) : Prop where
  /-- the loan belongs to variable `h` -/
  holder : loan.holder = h
  /-- the loan targets variable `h'` -/
  targetRoot : loan.target.root = h'
  /-- the loan's steps reach `x` through `x'` -/
  reaches : reachesVia x' loan.target.path x.span.path = true
  /-- the loan is exclusive whenever `x` is exclusive -/
  holderExcl : loan.target.exclusive = true ∨ g.exclusiveAt h x = false
  /-- the loan is exclusive unless `x'` is exclusive -/
  targetExcl : loan.target.exclusive = true ∨ g.exclusiveAt h' x' = true

/-- A reference held by variable `h` is covered iff it points into a target cell or a loan in
`g.loans` satisfies `CoverLoan`. -/
public theorem covered_iff {g : Ghost} {h : Nat} {x : Held} :
    g.covered h x = true ↔ x.span.path.root < g.base ∨ ∃ loan ∈ g.loans, CoverLoan g h x loan := by
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true']
  grind [CoverLoan]

/-- Variable `h`'s reference `x` is linked to variable `h'`'s reference `x'` iff some loan in
`g.loans` satisfies `LinkLoan`. -/
public theorem linked_iff {g : Ghost} {h h' : Nat} {x x' : Held} :
    g.linked h h' x x' = true ↔ ∃ loan ∈ g.loans, LinkLoan g h h' x x' loan := by
  simp only [linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  grind [LinkLoan]

/-- Whether two references held by different live variables either do not conflict, because
they do not overlap or both are shared, or one variable has a loan on the other. -/
@[expose]
public def pairOk (g : Ghost) (live : List Nat) (a b : Nat × Held) : Bool :=
  let (h, x) := a
  let (h', x') := b
  !(h != h' && live.contains h && live.contains h' && x.span.touches x'.span &&
        (g.exclusiveAt h x || g.exclusiveAt h' x')) ||
    g.linked h h' x x' ||
    g.linked h' h x' x

/-- The invariant that ties the checker's state to a state of the run, given the live levels. -/
@[expose]
public def inv (g : Ghost) (live : List Nat) (st : State) : Bool :=
  st.cells.length == g.base + g.ctx.vars.length && pointsDown st &&
    (List.range g.base).all (fun lvl => (st.cellAt lvl).all refFree) &&
    st.cells.all
      (fun v =>
        heldApart (held v) && (held v).all fun x => (st.cellAt x.span.path.root).all refFree) &&
    (List.range g.ctx.vars.length).all
      (fun h =>
        match g.varTy h, st.cellAt (g.base + h) with
        | some ty, some v => shapeOk ty v
        | _, _ => true) &&
    g.loans.all (fun l => l.holder < g.ctx.vars.length && l.target.root ≤ l.holder) &&
    (g.heldAt st).all (fun a => g.covered a.1 a.2) &&
    let all := g.heldAt st
    all.all fun a => all.all fun b => g.pairOk live a b

/-- `Ghost.inv`, one field per conjunct, read by name in proofs. This is proof-only evidence. -/
public structure Inv (g : Ghost) (live : List Nat) (st : State) : Prop where
  /-- the store has a cell for each target and each variable -/
  len : st.cells.length = g.base + g.ctx.vars.length
  /-- every reference points at an older cell -/
  down : pointsDown st = true
  /-- the target cells hold no reference -/
  targets : ∀ lvl, lvl < g.base → (st.cellAt lvl).all refFree = true
  /-- the references of one cell are apart, and each points at a cell without references -/
  cells :
    ∀ v ∈ st.cells,
      heldApart (held v) = true ∧ ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true
  /-- each variable's cell has the shape of its type -/
  shapes : ∀ h ty v, g.varTy h = some ty → st.cellAt (g.base + h) = some v → shapeOk ty v = true
  /-- every loan's holder is in scope, and its place's root is no younger than the holder -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder
  /-- every reference a variable holds is covered by its loans -/
  covered : ∀ a ∈ g.heldAt st, g.covered a.1 a.2 = true
  /-- no two references of live variables conflict without a loan -/
  pairs : ∀ a ∈ g.heldAt st, ∀ b ∈ g.heldAt st, g.pairOk live a b = true

/-- A variable with a recorded type lies in scope. -/
public theorem varTy_lt {g : Ghost} {h : Nat} {ty : Ty} (hty : g.varTy h = some ty) :
    h < g.ctx.vars.length := by
  unfold varTy at hty
  split at hty <;> simp_all

/-- The boolean invariant `Ghost.inv` holds iff the structured invariant `Ghost.Inv` holds. -/
public theorem inv_iff {g : Ghost} {live : List Nat} {st : State} :
    g.inv live st = true ↔ g.Inv live st := by
  simp only [inv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    and_assoc]
  refine
    ⟨fun ⟨a, b, c, d, e, f, i, j⟩ =>
      ⟨a, b, c, d, fun h _ _ hty hv => by simpa [hty, hv] using e h (varTy_lt hty), f, i, j⟩,
      fun h => ⟨h.len, h.down, h.targets, h.cells, fun lvl _ => ?_, h.scope, h.covered, h.pairs⟩⟩
  split <;>
    first
    | rfl
    | exact h.shapes _ _ _ ‹_› ‹_›

end Ghost

/-! ## Values, cells, shapes, and pushed variables -/

mutual
/-- A value points below a level exactly when every reference it holds does. -/
private theorem pointsBelow_held {lvl : Nat} :
    ∀ (v : Val), pointsBelow lvl v = true ↔ ∀ x ∈ held v, x.span.path.root < lvl
  | .unit | .scalar .. | .ref _ | .slice .. => by simp [pointsBelow, held]
  | .agg elems => allPointBelow_held elems 0
  | .enum _ payload => pointsBelow_held payload
/-- A list of values points below a level exactly when every reference it holds does. -/
private theorem allPointBelow_held {lvl : Nat} :
    ∀ (vs : List Val) (k : Nat),
      allPointBelow lvl vs = true ↔ ∀ x ∈ heldElems k vs, x.span.path.root < lvl
  | [], _ => by simp [allPointBelow, heldElems]
  | v :: vs, k => by
    simp [allPointBelow, heldElems, pointsBelow_held v, allPointBelow_held vs (k + 1), or_imp,
      forall_and]
end

/-- A value that points below level `a` also points below any higher level `b`. -/
public theorem pointsBelow_mono {a b : Nat} (hab : a ≤ b) :
    ∀ (v : Val), pointsBelow a v = true → pointsBelow b v = true := fun v h =>
  (pointsBelow_held v).mpr fun x hx => Nat.le_trans ((pointsBelow_held v).mp h x hx) hab

/-- Every reference held by a value pointing below `lvl` has root strictly below `lvl`. -/
public theorem held_root_lt {lvl : Nat} :
    ∀ (v : Val), pointsBelow lvl v = true → ∀ x ∈ held v, x.span.path.root < lvl := fun v =>
  (pointsBelow_held v).mp

/-- A value whose references point below a level points below it. -/
public theorem pointsBelow_of_held {lvl : Nat} {v : Val}
    (h : ∀ x ∈ held v, x.span.path.root < lvl) : pointsBelow lvl v = true :=
  (pointsBelow_held v).mpr h

/-- A reference-free value holds no references. -/
public theorem held_of_refFree : ∀ (v : Val), refFree v = true → held v = [] := fun v h =>
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => Nat.not_lt_zero _ (held_root_lt v h x hx)

/-- Looking up a cell after pushing `v` returns `v` at the top level and leaves older levels
unchanged. -/
public theorem cellAt_push (st : State) (v : Val) (lvl : Nat) :
    (st.push v).cellAt lvl = if lvl = st.cells.length then some v else st.cellAt lvl := by
  unfold State.cellAt State.push
  grind

/-- Every value stored in `st.cells` lies at some valid level of `st`. -/
private theorem State.mem_cells {st : State} {w : Val} (hw : w ∈ st.cells) :
    ∃ lvl, lvl < st.cells.length ∧ st.cellAt lvl = some w := by
  obtain ⟨i, hi, _⟩ := List.getElem_of_mem hw
  exact ⟨st.cells.length - 1 - i, by omega, by grind [State.cellAt]⟩

/-- A cell of the store is one of its cells. -/
public theorem State.cellAt_mem {st : State} {lvl : Nat} {cell : Val}
    (h : st.cellAt lvl = some cell) : cell ∈ st.cells := by
  unfold State.cellAt at h
  split at h <;>
    first
    | exact List.mem_of_getElem? h
    | cases h

/-- Every reference held in a state whose references point down names an existing cell. -/
public theorem root_lt_of_down {st : State} (hdown : pointsDown st = true) {w : Val}
    (hw : w ∈ st.cells) {x : Held} (hx : x ∈ held w) : x.span.path.root < st.cells.length := by
  obtain ⟨lvl, hl, hc⟩ := State.mem_cells hw
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown
  exact Nat.lt_trans (held_root_lt w (by simpa [hc] using hdown lvl hl) x hx) hl

/-- A non-empty store equals pushing its head onto its popped tail. -/
public theorem State.eq_push_pop {st : State} {v : Val} {rest : List Val}
    (h : st.cells = v :: rest) : st = st.pop.push v := by
  cases st
  simp_all [State.pop, State.push]

/-- Span touching is symmetric. -/
public theorem Span.touches_comm (a b : Span) : a.touches b = b.touches a := by
  unfold Span.touches
  grind

/-- Unpacking a successful `refPair` check reveals the pair's two exclusive reference fields and
non-linear flag. -/
public theorem refPair_eq {fields : TyList} {linear : Bool} {a b : Ty}
    (h : refPair fields linear = some (a, b)) :
    fields = .cons (.ref true a) (.cons (.ref true b) .nil) ∧ linear = false := by
  unfold refPair at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- A value has the shape of a type without references exactly when it holds no reference. -/
private theorem shapeOk_eq_refFree {ty : Ty} (v : Val) (hty : Lower.Ty.holdsRef ty = false) :
    shapeOk ty v = refFree v := by
  cases ty with
  | struct fields linear =>
    simp only [shapeOk]
    split
    · obtain ⟨rfl, rfl⟩ := refPair_eq ‹_›
      simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef] at hty
    · simp [hty]
  | _ => simp_all [shapeOk, Lower.Ty.holdsRef]

/-- A value without references has the shape of a type without references. -/
public theorem shapeOk_of_refFree {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (hv : refFree v = true) : shapeOk ty v = true := by rwa [shapeOk_eq_refFree v hty]

/-- A value with the shape of a type without references holds none. -/
public theorem refFree_of_shapeOk {ty : Ty} {v : Val} (hty : Lower.Ty.holdsRef ty = false)
    (h : shapeOk ty v = true) : refFree v = true := by rwa [← shapeOk_eq_refFree v hty]

/-- A value with the shape of a pair of exclusive references is a pair of references. -/
public theorem shapeOk_pair {a b : Ty} {v : Val}
    (h : shapeOk (.struct (.cons (.ref true a) (.cons (.ref true b) .nil)) false) v = true) :
    Lower.Ty.holdsRef a = false ∧
      Lower.Ty.holdsRef b = false ∧ ∃ p q, v = .agg [.ref p, .ref q] := by
  simp only [shapeOk, refPair, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  split at h <;> simp_all

/-- A value with the shape of a type and without references is of a type without references. -/
public theorem holdsRef_of_shapeOk {t : Ty} {v : Val} (h : shapeOk t v = true)
    (hv : refFree v = true) : Lower.Ty.holdsRef t = false := by
  cases t with
  | ref _ _
  | slice _ _ => cases v <;> simp_all [shapeOk, refFree, pointsBelow]
  | struct fs l =>
    cases hp : refPair fs l
    · simp_all [shapeOk]
    obtain ⟨rfl, rfl⟩ := refPair_eq hp
    obtain ⟨_, _, rfl⟩ := (shapeOk_pair h).2.2
    simp [refFree, pointsBelow, allPointBelow] at hv
  | _ => simp_all [shapeOk]

/-- The checker's state with one more variable, of type `ty`. -/
@[expose]
public def Ghost.pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) : Ghost :=
  { g with ctx := g.ctx.push ty binder }

/-- Pushing a new variable preserves the recorded types of all older variables. -/
public theorem Ghost.varTy_pushVar (g : Ghost) (ty : Ty) (binder : Check.Binder) {h : Nat}
    (hh : h < g.ctx.vars.length) : (g.pushVar ty binder).varTy h = g.varTy h := by
  simp only [Ghost.varTy, Ghost.pushVar, Check.Ctx.push]
  grind

/-- The references held after a push are those held before and those of the pushed value. -/
public theorem Ghost.heldAt_push {g : Ghost} {st : State} {v : Val} (ty : Ty)
    (binder : Check.Binder) (hlen : st.cells.length = g.base + g.ctx.vars.length) :
    (g.pushVar ty binder).heldAt (st.push v) =
      g.heldAt st ++ (held v).map (g.ctx.vars.length, ·) := by
  simp only [Ghost.heldAt, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.range_succ,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, cellAt_push, hlen,
    ↓reduceIte]
  rw [List.flatMap_def, List.flatMap_def]
  exact
    congrArg (· ++ _)
      (congrArg List.flatten
        (List.map_congr_left fun h hh => by simp [Nat.ne_of_lt (List.mem_range.mp hh)]))

/-- Every entry in `Ghost.heldAt` belongs to an in-scope variable level. -/
public theorem mem_heldAt_lt {g : Ghost} {st : State} {a : Nat × Held} (ha : a ∈ g.heldAt st) :
    a.1 < g.ctx.vars.length := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha
  grind

/-- A value pushed as a new variable, with its type, binder and targets. This is data. -/
public structure Pushed where
  /-- the type of the new variable -/
  ty : Ty
  /-- how the new variable is bound -/
  binder : Check.Binder
  /-- the places the value points at -/
  targets : List Target
  /-- the value -/
  v : Val

/-- The checker's state after a value is pushed as a new variable that borrows its targets. -/
@[expose]
public def Ghost.pushed (g : Ghost) (p : Pushed) : Ghost :=
  { g.pushVar p.ty p.binder with loans := p.targets.map (⟨g.ctx.vars.length, ·⟩) ++ g.loans }

/-- The checker's state after a `let` binds a value of type `ty` that points at `targets`. -/
@[expose]
public def Ghost.value (g : Ghost) (ty : Ty) (targets : List Target) : Ghost :=
  g.pushed ⟨ty, .local, targets, .unit⟩

/-- Pushing a variable preserves the exclusiveness of every older variable's reference slot. -/
public theorem Ghost.exclusiveAt_pushed (g : Ghost) (p : Pushed) {h : Nat}
    (hh : h < g.ctx.vars.length) (x : Held) : (g.pushed p).exclusiveAt h x = g.exclusiveAt h x := by
  show (g.pushVar p.ty p.binder).exclusiveAt h x = g.exclusiveAt h x
  simp only [Ghost.exclusiveAt, Ghost.varTy_pushVar g p.ty p.binder hh]

/-- The newly pushed variable has the pushed type at the top level. -/
public theorem Ghost.varTy_pushed_top (g : Ghost) (p : Pushed) :
    (g.pushed p).varTy g.ctx.vars.length = some p.ty := by
  simp [Ghost.pushed, Ghost.varTy, Ghost.pushVar, Check.Ctx.push]

/-! ## Loan coverage, pair transport, and invariant morphisms -/

/-- Proof-only evidence that loans covering `(h, x)` in `g` transport to `(h', x)` in `g'`. -/
public structure CoverMap (g g' : Ghost) (h h' : Nat) (x : Held) : Prop where
  /-- the target base offset is unchanged -/
  base : g'.base = g.base
  /-- slot exclusiveness of `(h', x)` in `g'` matches `(h, x)` in `g` -/
  excl : g'.exclusiveAt h' x = g.exclusiveAt h x
  /-- every loan of `h` rooted at `x` transports to a loan of `h'` in `g'` -/
  loans :
    ∀ l ∈ g.loans,
      l.holder = h → g.base + l.target.root = x.span.path.root → (⟨h', l.target⟩ : Loan) ∈ g'.loans

/-- A reference covered in `g` stays covered in `g'` when base and exclusiveness match and every
covering loan of `h` transports to a loan of `h'` in `g'`. -/
public theorem Ghost.covered_of_map {g g' : Ghost} {h h' : Nat} {x : Held}
    (hc : g.covered h x = true) (m : CoverMap g g' h h' x) : g'.covered h' x = true := by
  rw [Ghost.covered_iff] at hc ⊢
  exact
    hc.imp (by grind [m.base]) fun ⟨l, hl, cover⟩ =>
      ⟨⟨h', l.target⟩, m.loans l hl cover.holder cover.root, rfl, by grind [m.base, cover.root],
        cover.steps, by grind [m.excl, cover.exclusive]⟩

/-- Pair compatibility is symmetric. -/
private theorem Ghost.pairOk_comm (g : Ghost) (live : List Nat) (a b : Nat × Held) :
    g.pairOk live a b = g.pairOk live b a := by
  simp only [Ghost.pairOk, Span.touches_comm b.2.span a.2.span, bne_comm (a := b.1)]
  grind

/-- Proof-only evidence that a compatible pair `(a, b)` in `(g, live)` stays compatible in
`(g', live')`. -/
private structure PairLoanMap (g g' : Ghost) (live live' : List Nat) (a b : Nat × Held) : Prop where
  /-- exclusiveness of `a` is unchanged -/
  exclA : g'.exclusiveAt a.1 a.2 = g.exclusiveAt a.1 a.2
  /-- exclusiveness of `b` is unchanged -/
  exclB : g'.exclusiveAt b.1 b.2 = g.exclusiveAt b.1 b.2
  /-- every loan of either holder survives into `g'` -/
  loans : ∀ l ∈ g.loans, (l.holder = a.1 ∨ l.holder = b.1) → l ∈ g'.loans
  /-- any pair live in `live'` was live in `live` -/
  liveSub : a.1 ∈ live' → b.1 ∈ live' → a.1 ∈ live ∧ b.1 ∈ live

/-- A fine pair stays fine when exclusiveness agrees, every loan of either holder survives, and
any pair live in `live'` was live in `live`. -/
private theorem Ghost.pairOk_of_loans {g g' : Ghost} {live live' : List Nat} {a b : Nat × Held}
    (h : g.pairOk live a b = true) (m : PairLoanMap g g' live live' a b) :
    g'.pairOk live' a b = true := by
  have hexA := m.exclA
  have hexB := m.exclB
  have hloans := m.loans
  have hlive := m.liveSub
  simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, hexA, hexB] at h ⊢
  grind

/-- Proof-only evidence that a store update from `st` to `st'` keeps store length and preserves
every cell or replaces a reference-free cell with another reference-free cell. -/
public structure CellMorph (st st' : State) : Prop where
  /-- the updated store has the same number of cells -/
  len : st'.cells.length = st.cells.length
  /-- every cell of `st'` matches `st` or stays reference-free -/
  cell :
    ∀ lvl w',
      st'.cellAt lvl = some w' →
        ∃ w, st.cellAt lvl = some w ∧ (w' = w ∨ refFree w = true ∧ refFree w' = true)

/-- Proof-only evidence that two ghost states agree on variables, loans, and target base. -/
public structure Ghost.SameState (g g' : Ghost) : Prop where
  /-- the checker variable frames agree -/
  vars : g'.ctx.vars = g.ctx.vars
  /-- the active loan lists agree -/
  loans : g'.loans = g.loans
  /-- the target base offsets agree -/
  base : g'.base = g.base

/-- Proof-only evidence that `loans'` widens `g.loans` while staying in scope for `g`. -/
public structure LoanWiden (g : Ghost) (loans' : List Loan) : Prop where
  /-- every existing loan remains in `loans'` -/
  sub : ∀ l ∈ g.loans, l ∈ loans'
  /-- every loan in `loans'` is in scope and rooted no younger than its holder -/
  scope : ∀ l ∈ loans', l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder

/-- Proof-only evidence that a transition from `(g, live, st)` to `(g', live', st')` keeps or
shrinks the variable frame, preserves or replaces reference-free cells with reference-free cells,
preserves loans of surviving holders, and narrows the live set. -/
private structure SubMorph (g g' : Ghost) (live live' : List Nat) (st st' : State) : Prop where
  /-- the target store has a cell for each target and surviving variable -/
  len : st'.cells.length = g'.base + g'.ctx.vars.length
  /-- the target base offset is unchanged -/
  base : g'.base = g.base
  /-- the variable frame does not grow -/
  varsLe : g'.ctx.vars.length ≤ g.ctx.vars.length
  /-- surviving variables keep their types -/
  varTy : ∀ h < g'.ctx.vars.length, g'.varTy h = g.varTy h
  /-- every cell of `st'` matches `st` or stays reference-free -/
  cell :
    ∀ lvl w',
      st'.cellAt lvl = some w' →
        ∃ w, st.cellAt lvl = some w ∧ (w' = w ∨ refFree w = true ∧ refFree w' = true)
  /-- every loan of `g'` is in scope and rooted no younger than its holder -/
  scope : ∀ l ∈ g'.loans, l.holder < g'.ctx.vars.length ∧ l.target.root ≤ l.holder
  /-- every loan of `g` belonging to a surviving variable remains in `g'` -/
  loansAt : ∀ l ∈ g.loans, l.holder < g'.ctx.vars.length → l ∈ g'.loans
  /-- every surviving variable live in `live'` was live in `live` -/
  liveSub : ∀ h ∈ live', h < g'.ctx.vars.length → h ∈ live

/-- Any `SubMorph` maps every reference held in the new store back to the original store. -/
private theorem SubMorph.held_sub {g g' : Ghost} {live live' : List Nat} {st st' : State}
    (m : SubMorph g g' live live' st st') : ∀ a ∈ g'.heldAt st', a ∈ g.heldAt st := by
  rintro ⟨hv, x⟩ ha
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at ha ⊢
  obtain ⟨hv', hlt, ha⟩ := ha
  split at ha <;> simp only [List.mem_map, List.not_mem_nil] at ha
  obtain ⟨y, hy, heq⟩ := ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨w, hw, rfl | ⟨-, hf⟩⟩ := m.cell (g'.base + hv') _ ‹_›
  · exact ⟨hv', Nat.lt_of_lt_of_le hlt m.varsLe, by simp [← m.base, hw, hy]⟩
  · simp [held_of_refFree _ hf] at hy

/-- Any `SubMorph` transition preserves `Ghost.Inv`, unifying frame restriction, live-set
monotonicity, loan widening, and reference-free store updates. -/
private theorem Ghost.Inv.of_sub {g g' : Ghost} {live live' : List Nat} {st st' : State}
    (h : g.Inv live st) (m : SubMorph g g' live live' st st') : g'.Inv live' st' := by
  have hfreeAt : ∀ lvl, (st.cellAt lvl).all refFree = true → (st'.cellAt lvl).all refFree = true :=
    fun lvl hl => by
    rcases hw' : st'.cellAt lvl with _ | w'
    · rfl
    obtain ⟨w, hw, rfl | ⟨-, hf⟩⟩ := m.cell lvl w' hw' <;> simp_all
  have hexcl : ∀ hv < g'.ctx.vars.length, ∀ x, g'.exclusiveAt hv x = g.exclusiveAt hv x :=
    fun hv hlt _ => by simp only [Ghost.exclusiveAt, m.varTy hv hlt]
  refine
    ⟨m.len, ?_, fun lvl hl => hfreeAt lvl (h.targets lvl (by grind [m.base])), ?_, ?_, m.scope,
      fun a ha =>
      Ghost.covered_of_map (h.covered a (m.held_sub a ha))
        ⟨m.base, hexcl a.1 (mem_heldAt_lt ha) a.2, fun l hl hh _ => by
          rw [← hh]
          exact m.loansAt l hl (by grind [mem_heldAt_lt ha])⟩,
      fun a ha b hb =>
      Ghost.pairOk_of_loans (h.pairs a (m.held_sub a ha) b (m.held_sub b hb))
        ⟨hexcl a.1 (mem_heldAt_lt ha) a.2, hexcl b.1 (mem_heldAt_lt hb) b.2, fun l hl hlr =>
          m.loansAt l hl (by grind [mem_heldAt_lt ha, mem_heldAt_lt hb]), fun h1 h2 =>
          ⟨m.liveSub _ h1 (mem_heldAt_lt ha), m.liveSub _ h2 (mem_heldAt_lt hb)⟩⟩⟩
  · have hd := h.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl
    rcases hw' : st'.cellAt lvl with _ | w'
    · rfl
    obtain ⟨w, hw, rfl | ⟨-, hf⟩⟩ := m.cell lvl w' hw'
    · simpa [hw] using hd lvl (by grind [h.len, m.len, m.base, m.varsLe])
    · exact pointsBelow_mono (Nat.zero_le _) w' hf
  · intro w' hw'
    obtain ⟨lvl, -, hc⟩ := State.mem_cells hw'
    obtain ⟨w, hw, rfl | ⟨-, hf⟩⟩ := m.cell lvl w' hc
    · obtain ⟨ha, hp⟩ := h.cells w' (State.cellAt_mem hw)
      exact ⟨ha, fun x hx => hfreeAt _ (hp x hx)⟩
    · simp [held_of_refFree _ hf, heldApart]
  · intro hv ty w' ht hw'
    obtain ⟨w, hw, rfl | ⟨hfw, hfw'⟩⟩ := m.cell (g'.base + hv) w' hw'
    · exact h.shapes hv ty w' ((m.varTy hv (Ghost.varTy_lt ht)).symm.trans ht) (by rwa [← m.base])
    · exact
        shapeOk_of_refFree
          (holdsRef_of_shapeOk
            (h.shapes hv ty w ((m.varTy hv (Ghost.varTy_lt ht)).symm.trans ht) (by rwa [← m.base]))
            hfw)
          hfw'

/-- The invariant depends on the checker's state only through its variables, loans, and base. -/
public theorem Ghost.Inv.congr {g g' : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    (same : Ghost.SameState g g') : g'.Inv live st :=
  h.of_sub
    ⟨by grind [h.len, same.vars, same.base], same.base, by grind [same.vars], fun _ _ => by
      simp [Ghost.varTy, same.vars], fun _ w' hw' => ⟨w', hw', .inl rfl⟩, fun l hlm => by
      simpa [same.vars] using h.scope l (by rwa [← same.loans]), fun l hlm _ => by rwa [same.loans],
      fun _ hx _ => hx⟩

/-- The invariant depends on a state only through its cells. -/
public theorem Ghost.Inv.ofCells {g : Ghost} {live : List Nat} {st st' : State} (h : g.Inv live st)
    (hcells : st'.cells = st.cells) : g.Inv live st' :=
  h.of_sub
    ⟨by rw [hcells, h.len], rfl, Nat.le_refl _, fun _ _ => rfl, fun _ w' hw' =>
      ⟨w', by simpa [State.cellAt, hcells] using hw', .inl rfl⟩, h.scope, fun _ hl _ => hl,
      fun _ hx _ => hx⟩

/-- `Ghost.Inv` is antitonic in the set of live variables. -/
public theorem Ghost.Inv.mono {g : Ghost} {live live' : List Nat} {st : State} (h : g.Inv live st)
    (hsub : ∀ x ∈ live', x ∈ live) : g.Inv live' st :=
  h.of_sub
    ⟨h.len, rfl, Nat.le_refl _, fun _ _ => rfl, fun _ w' hw' => ⟨w', hw', .inl rfl⟩, h.scope,
      fun _ hl _ => hl, fun x hx _ => hsub x hx⟩

/-- Incrementing the step counter preserves `Ghost.Inv`. -/
public theorem Ghost.Inv.tick {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    g.Inv live st.tick :=
  h.ofCells rfl

/-- Widening a ghost's loan list with in-scope loans preserves `Ghost.Inv`. -/
public theorem Ghost.Inv.widenLoans {g : Ghost} {live : List Nat} {st : State} {loans' : List Loan}
    (h : g.Inv live st) (w : LoanWiden g loans') :
    ({ g with loans := loans' } : Ghost).Inv live st :=
  h.of_sub
    ⟨h.len, rfl, Nat.le_refl _, fun _ _ => rfl, fun _ w' hw' => ⟨w', hw', .inl rfl⟩, w.scope,
      fun l hl _ => w.sub l hl, fun _ hx _ => hx⟩

/-- Replacing cells in place while keeping every modified cell reference-free preserves
`Ghost.Inv`. -/
public theorem Ghost.Inv.of_cellMorph {g : Ghost} {live : List Nat} {st st' : State}
    (h : g.Inv live st) (m : CellMorph st st') : g.Inv live st' :=
  h.of_sub
    ⟨m.len.trans h.len, rfl, Nat.le_refl _, fun _ _ => rfl, m.cell, h.scope, fun _ hl _ => hl,
      fun _ hx _ => hx⟩

/-- The invariant after a variable is pushed, with loans added for it, gives the invariant before
the push when the old loans' holders are old variables: no other cell points at the youngest. -/
public theorem Ghost.inv_pop {g : Ghost} {live : List Nat} {st : State} {p : Pushed}
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : (g.pushed p).Inv live (st.push p.v)) : g.Inv live st :=
  h.of_sub
    ⟨by grind [h.len, State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push], rfl, by
      simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push], fun _ hlt =>
      (Ghost.varTy_pushVar g _ _ hlt).symm, fun _ w' hw' =>
      ⟨w', by grind [State.cellAt, cellAt_push], .inl rfl⟩, fun l hl =>
      ⟨hscope l hl, (h.scope l (by simp [Ghost.pushed, hl])).2⟩, fun l hl hh =>
      (List.mem_append.mp hl).resolve_left fun he => by grind [Ghost.pushed], fun _ hx _ => hx⟩

/-- The invariant of a ghost with one more variable, its last, gives the invariant without it
on the state with the youngest cell popped. -/
public theorem Ghost.Inv.pop {g : Ghost} {live : List Nat} {st : State} {v : Check.Var}
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : (g.pushVar v.ty v.binder).Inv live st) : g.Inv live st.pop := by
  obtain ⟨_ | ⟨val, _⟩, _, _⟩ := st
  · grind [h.len, Ghost.pushVar, Check.Ctx.push]
  · exact
      Ghost.inv_pop (p := ⟨v.ty, v.binder, [], val⟩) hscope
        (h.congr ⟨rfl, by simp [Ghost.pushed, Ghost.pushVar], rfl⟩)

/-- What pushing a value as a new variable needs. This is proof-only evidence. -/
public structure PushOk (g : Ghost) (live : List Nat) (st : State) (p : Pushed) (live' : List Nat) :
    Prop where
  /-- the invariant before the push -/
  old : g.Inv live st
  /-- the old variables live after the push were live before it -/
  liveSub : ∀ h ∈ live', h < g.ctx.vars.length → h ∈ live
  /-- the value's references point at existing cells -/
  down : pointsBelow st.cells.length p.v = true
  /-- the value's references are apart -/
  apart : heldApart (held p.v) = true
  /-- the value's references point at cells without references -/
  pointsAt : ∀ x ∈ held p.v, (st.cellAt x.span.path.root).all refFree = true
  /-- the value has the shape of its type -/
  shape : shapeOk p.ty p.v = true
  /-- the places the value points at are rooted at old variables -/
  scope : ∀ t ∈ p.targets, t.root ≤ g.ctx.vars.length
  /-- the new variable's loans cover its references -/
  covered : ∀ x ∈ held p.v, (g.pushed p).covered g.ctx.vars.length x = true
  /-- the value's references conflict with no old live reference without a loan -/
  pairs :
    ∀ x ∈ held p.v, ∀ b ∈ g.heldAt st, (g.pushed p).pairOk live' (g.ctx.vars.length, x) b = true

/-- Pushing a value as a new variable keeps the invariant when the value's own references are
fine. The old cells do not move, and the old loans still cover and link what they did. -/
public theorem Ghost.Inv.push {g : Ghost} {live live' : List Nat} {st : State} {p : Pushed}
    (h : PushOk g live st p live') : (g.pushed p).Inv live' (st.push p.v) := by
  have hcell : ∀ lvl < st.cells.length, (st.push p.v).cellAt lvl = st.cellAt lvl := fun _ hl => by
    simp [cellAt_push, Nat.ne_of_lt hl]
  have hheld :
    (g.pushed p).heldAt (st.push p.v) = g.heldAt st ++ (held p.v).map (g.ctx.vars.length, ·) :=
    Ghost.heldAt_push p.ty p.binder h.old.len
  refine
    ⟨by grind [h.old.len, State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push], ?_,
      fun lvl (hl : lvl < g.base) => by
      simpa [hcell lvl (by grind [h.old.len])] using h.old.targets lvl hl, ?_, ?_, ?_, ?_, ?_⟩
  · have hd := h.old.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl
    by_cases heq : lvl = st.cells.length
    · simpa [cellAt_push, heq] using h.down
    · simpa [cellAt_push, heq] using hd lvl (by grind [State.push])
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact
        ⟨h.apart, fun x hx => by simpa [hcell _ (held_root_lt _ h.down x hx)] using h.pointsAt x hx⟩
    · exact
        ⟨(h.old.cells _ hw).1, fun x hx => by
          simpa [hcell _ (root_lt_of_down h.old.down hw hx)] using (h.old.cells _ hw).2 x hx⟩
  · intro hv t w ht hw
    by_cases hlt : hv < g.ctx.vars.length
    · exact
        h.old.shapes hv t w ((Ghost.varTy_pushVar g p.ty p.binder hlt).symm.trans ht)
          ((hcell _ (by grind [h.old.len])).symm.trans hw)
    · obtain rfl : hv = g.ctx.vars.length := by
        grind [Ghost.varTy_lt ht, Ghost.pushed, Ghost.pushVar, Check.Ctx.push]
      rw [Ghost.varTy_pushed_top, Option.some.injEq] at ht
      simp [cellAt_push, h.old.len, Ghost.pushed, Ghost.pushVar] at hw
      subst ht hw
      exact h.shape
  · intro l hl
    rcases List.mem_append.mp hl with hm | hl
    · obtain ⟨_, ht, rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.lt_succ_self _, h.scope _ ht⟩
    · exact ⟨Nat.lt_succ_of_lt (h.old.scope l hl).1, (h.old.scope l hl).2⟩
  · intro a ha
    rcases List.mem_append.mp (by rwa [hheld] at ha) with ha | hxm
    · exact
        Ghost.covered_of_map (h.old.covered a ha)
          ⟨rfl, Ghost.exclusiveAt_pushed g p (mem_heldAt_lt ha) a.2, fun l hl hh _ => by
            cases l <;> simp_all [Ghost.pushed]⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hxm
      exact h.covered x hx
  · intro a ha b hb
    simp only [hheld, List.mem_append, List.mem_map] at ha hb
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · exact
        Ghost.pairOk_of_loans (h.old.pairs a ha b hb)
          ⟨Ghost.exclusiveAt_pushed g p (mem_heldAt_lt ha) a.2,
            Ghost.exclusiveAt_pushed g p (mem_heldAt_lt hb) b.2, fun l hl _ => by
            simp [Ghost.pushed, hl], fun h1 h2 =>
            ⟨h.liveSub _ h1 (mem_heldAt_lt ha), h.liveSub _ h2 (mem_heldAt_lt hb)⟩⟩
    · simpa [Ghost.pairOk_comm] using h.pairs y hy a ha
    · exact h.pairs x hx b hb
    · simp [Ghost.pairOk]

/-- Proof-only evidence that pushing `p` introduces a reference-free value of a reference-free type
with every surviving live variable in `live'` already live in `live`. -/
public structure RefFreeOk (g : Ghost) (live live' : List Nat) (p : Pushed) : Prop where
  /-- the pushed value holds no reference -/
  valFree : refFree p.v = true
  /-- the pushed type holds no reference -/
  tyFree : Lower.Ty.holdsRef p.ty = false
  /-- every older variable live in `live'` was live in `live` -/
  liveSub : ∀ x ∈ live', x < g.ctx.vars.length → x ∈ live

/-- Pushing a value without references as a new variable of a type without references keeps
the invariant, for any live variables among which the old ones are live before the push. -/
public theorem Ghost.Inv.pushRefFree {g : Ghost} {live live' : List Nat} {st : State} {p : Pushed}
    (h : g.Inv live st) (ok : RefFreeOk g live live' p) :
    (g.pushVar p.ty p.binder).Inv live' (st.push p.v) :=
  have hh := held_of_refFree _ ok.valFree
  (Ghost.Inv.push (p := ⟨p.ty, p.binder, [], p.v⟩) (live' := live')
        ⟨h, ok.liveSub, pointsBelow_mono (Nat.zero_le _) _ ok.valFree, by simp [hh, heldApart], by
          simp [hh], shapeOk_of_refFree ok.tyFree ok.valFree, by simp, by simp [hh], by
          simp [hh]⟩).congr
    ⟨rfl, by simp [Ghost.pushed, Ghost.pushVar], rfl⟩

/-- Inputs of one function run for borrow soundness, holding the evaluation context, callable
signatures, function, argument values, and initial world. This is data. -/
public structure FnRun where
  /-- the evaluation context -/
  ctx : Ctx
  /-- the signatures of callable functions -/
  callable : List (String × Sig)
  /-- the function being evaluated -/
  fn : Fn
  /-- the argument values passed at entry -/
  args : List Val
  /-- the initial world -/
  world : World

/-! ## The checker's state along a run -/

/-- A visit of a run with the checker's state at it. This is data. -/
public structure CVisit where
  /-- the visit -/
  visit : Visit
  /-- the checker's state at the visit's term -/
  ghost : Ghost

/-- The checker's state at arm `k` of a `match` on an enum with the given payload types. -/
@[expose]
public def Ghost.arm (g : Ghost) (payloads : TyList) (k : Nat) : Ghost :=
  { g with ctx := g.ctx.push ((payloads.get? k).getD .unit) .payload }

mutual
/-- The visits of a run of a term from a state, each with the checker's state at it. -/
@[expose]
public def cvisits (ctx : Ctx) (g : Ghost) : Exp → State → List CVisit
  | e@(.atom _), st | e@(.bin ..), st | e@(.checked ..), st | e@(.un ..), st | e@(.read _), st |
    e@(.borrow ..), st | e@(.borrow2 ..), st | e@(.slice ..), st | e@(.len _), st | e@(.mk ..), st |
    e@(.ctor ..), st | e@(.call ..), st | e@.brk, st | e@.cont, st | e@(.ret _), st =>
    [⟨⟨e, st⟩, g⟩]
  | e@(.letIn ty bound body), st =>
    let inner := g.ctx.push ty .local
    let boundLive := g.liveAfter ++ usedLevels inner body
    let targets := (borrowExp g.borrowCtx g.loans boundLive bound).toOption.getD []
    let bodyGhost : Ghost :=
      { g with
        ctx := inner, loans := targets.map (⟨inner.vars.length - 1, ·⟩) ++ g.loans }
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
      { g with
        ctx := { g.ctx.push (.scalar ty) .counter with inLoop := true },
        liveAfter := g.liveAfter ++ usedLevels g.ctx e }
    ⟨⟨e, st⟩, g⟩ ::
      match lo.evalScalar ctx.width st.cells ty, hi.evalScalar ctx.width st.cells ty with
      | some l, some h =>
        if h - l ≤ limit then
          visitIterate (fun i s => cvisits ctx bodyGhost body (s.push (.scalar ty i)))
            (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) (h - l) l st.tick
        else []
      | _, _ => []
/-- The visits of a run of arm `k` of a list of arms, with the checker's state at each arm. -/
@[expose]
public def cvisitArm (ctx : Ctx) (armGhost : Nat → Ghost) : ExpList → Nat → State → List CVisit
  | .nil, _, _ => []
  | .cons arm rest, k, st =>
    match k with
    | 0 => cvisits ctx (armGhost 0) arm st
    | k + 1 => cvisitArm ctx (fun i => armGhost (i + 1)) rest k st
end

/-- Whether a visit keeps the invariant with its checker's state, the live variables being those
used at its term or after it, and the checks accept its term in that state. -/
@[expose]
public def CVisit.good (cv : CVisit) : Bool :=
  let g := cv.ghost
  g.inv (g.liveAfter ++ usedLevels g.ctx cv.visit.exp) cv.visit.state &&
    (Check.typeOf g.ctx cv.visit.exp).toOption.isSome &&
    (borrowExp g.borrowCtx g.loans g.liveAfter cv.visit.exp).toOption.isSome

/-- The checker's state at a function's body, with `base` target cells below the parameters. -/
@[expose]
public def Ghost.entry (width : Width) (callable : List (String × Sig)) (f : Fn) (base : Nat) :
    Ghost where
  ctx :=
    { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
      inLoop := false, callable }
  loans := []
  liveAfter := []
  base := base

/-- The visits of a run of a function's body, each with the checker's state at it. -/
@[expose]
public def fnCVisits (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World) : List CVisit :=
  match entryCells f.sig.params args 0 with
  | some entry =>
    cvisits ctx (Ghost.entry ctx.width callable f entry.targets.length) f.body
      { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
  | none => []

/-- Whether an outcome of a term keeps the invariant, given the checker's state at the term:
with its value pushed as a new live variable whose loans are the places `Borrow.borrowExp` gives,
as a `let` binds it, or, after `break`, `continue` or `return`, with the variables used after. -/
@[expose]
public def Ghost.post (g : Ghost) (e : Exp) (out : Outcome) : Bool :=
  match out.signal with
  | .normal v =>
    match Check.typeOf g.ctx e, borrowExp g.borrowCtx g.loans g.liveAfter e with
    | .ok (some ty), .ok targets =>
      let n := g.ctx.vars.length
      let valueGhost : Ghost :=
        { g with
          ctx := g.ctx.push ty .local, loans := targets.map (⟨n, ·⟩) ++ g.loans }
      valueGhost.inv (g.liveAfter ++ [n]) (out.state.push v)
    | _, _ => false
  | _ => g.inv g.liveAfter out.state

/-- Whether the outcome of a visit's term, if it has one, keeps the invariant. -/
@[expose]
public def CVisit.postOk (ctx : Ctx) (cv : CVisit) : Bool :=
  match cv.visit.exp.eval ctx cv.visit.state with
  | some out => cv.ghost.post cv.visit.exp out
  | none => true

/-- Every visit of a run of a function that passes the checks keeps the invariant with the
checker's state at it, and the checks accept its term in that state. -/
@[expose]
public def Preserved : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) (world : World),
    Premises ctx callable f args → ∀ cv ∈ fnCVisits ctx callable f args world, cv.good

end Millipede.Borrow.NoAlias
