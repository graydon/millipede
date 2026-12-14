module

public import Millipede.Meta.AtomicRules
public import Millipede.Meta.Proofs
public meta import Millipede.Meta.Proofs

/-!
# Failure atomicity

A function marked `atomic`, `mp def atomic f …`, returns a `Result`, and when it returns `err` it
leaves each of its exclusive reference parameters as it was. `mp def` checks the body for the shape
that gives this, which is to validate and then commit: on every path, no write to an exclusive
parameter comes before a point that may return `err`. A call of another atomic function writes
only when it gives `ok`, so its write counts from the `ok` arm of a `match` on its result, and
counts not at all when its result is returned as it is. A body without the shape is refused with
the write and the return that may follow it.

The postcondition of an atomic function is its `ensures` clause conjoined with
`∀ e, result = err e → p' = p` for each exclusive parameter `p`, so a caller in any module reads
the guarantee from the declaration. An exclusive slice `s` gives back an array of its length, and
its clause is `s' = s.toVector`. `mp def` proves that clause as its own theorem `f.atomic`, a
triple, by `vcgen` with an invariant for each loop that the check computes from where the writes
lie, and proves the specification `f.spec` from `f.atomic` with `Atomic.post_and`, so the
automation or `mp prove f` proves the `ensures` clause alone. A generic function's holds for
every value of its parameters.

An effectful function may be atomic too. Its clause speaks of its exclusive parameters alone: on
`err` they are as they were, while the world may have advanced, since a call of the world before
the validation that fails is not undone. Its `f.atomic` is stated as its specification is, and a
loop whose body calls the world carries the world first. The postcondition of an effectful
function that publishes `keeps` holds the relation of each guarded place it is lent as well,
`withClause` conjoins it last, and `specTactic` splits both clauses off with `Effect.post_and`.

A call that lends an exclusive slice of a tracked place writes that place. An atomic function
does not lend one to an atomic callee: the callee's clause gives back the slice's elements
unchanged, and the proof does not read that writing them back leaves the place as it was.
-/

@[expose] public meta section

namespace Millipede.Meta.Atomic

open Lean Elab Command Term Meta
open Millipede.Core

/-- What the check knows at one point of a body. This is data, and each write is described for a
refusal. -/
structure Dirt where
  /-- a write to an exclusive parameter that may have happened on some path to this point -/
  write? : Option String := none
  /-- the variables that hold the results of calls of atomic functions that wrote an exclusive
  parameter if they gave `ok`, by unique id, each with its write -/
  pending : List (Nat × String) := []
  deriving Inhabited

namespace Dirt

/-- The point where two paths meet, at which a write of either may have happened. -/
def join (a b : Dirt) : Dirt :=
  { write? := a.write? <|> b.write?
    pending := a.pending ++ b.pending.filter fun (id, _) => !a.pending.any (·.1 == id) }

/-- Whether two points know the same, which ends the iteration over a loop. -/
def same (a b : Dirt) : Bool :=
  a.write?.isSome == b.write?.isSome && a.pending.length == b.pending.length

/-- Whether no write may have happened, so a return of `err` here leaves every parameter as it
was. -/
def clean (d : Dirt) : Bool := d.write?.isNone && d.pending.isEmpty

/-- The point after the result in `id` is used other than by a `match` or a return, after which
its write counts whatever it gave. -/
def spend (d : Dirt) (id : Nat) : Dirt :=
  match d.pending.find? (·.1 == id) with
  | some (_, w) => { write? := d.write? <|> some w, pending := d.pending.filter (·.1 != id) }
  | none => d

end Dirt

/-- How a block ends: where it falls through, when it can, and where it leaves by `break` and by
`continue`. This is data. -/
structure Flow where
  /-- the point after the block, when it can fall through -/
  next? : Option Dirt
  /-- the points of its `break`s -/
  brks : List Dirt := []
  /-- the points of its `continue`s -/
  conts : List Dirt := []

/-- Two ways through a block that are alternatives, such as the branches of an `if`. -/
def Flow.merge (a b : Flow) : Flow :=
  { next? := match a.next?, b.next? with
      | some x, some y => some (x.join y)
      | x, y => x <|> y
    brks := a.brks ++ b.brks, conts := a.conts ++ b.conts }

/-- What the proof of `f.atomic` needs of one loop, in the order `vcgen` meets the loops. This is
data. -/
structure LoopHint where
  /-- whether no write may have happened when the loop starts an iteration -/
  clean : Bool
  /-- the number of variables the loop carries -/
  carried : Nat
  /-- the exclusive parameters among them, each with its position -/
  params : List (Nat × Name)
  /-- whether the body may `return`; a loop that cannot has a state whose returned value is of
  type `Empty` -/
  returns : Bool
  /-- whether the loop carries the world, first among its variables, as a loop of an effectful
  function does when its body calls the world -/
  world : Bool := false
  /-- the exclusive slice parameters, whose values the body writes as the arrays `toVector` gives -/
  slices : List Name := []

/-- What the check reads of the function. This is data. -/
structure Ctx where
  /-- the environment, which says which callees are atomic -/
  env : Environment
  /-- the exclusive parameters, by unique id and name -/
  params : List (Nat × Name)
  /-- the variables whose writes count: the exclusive parameters and references that borrow them -/
  tracked : List Nat
  /-- the variables in scope, by unique id -/
  scope : List Nat
  /-- the function, for a refusal -/
  fn : Name
  /-- whether the function is effectful, so that a loop whose body calls the world carries it -/
  effectful : Bool := false
  /-- the exclusive slice parameters, whose values the body writes as arrays -/
  slices : List Name := []

/-- The check, which collects the hints of the loops it meets. -/
abbrev M := StateT (Array LoopHint) MetaM

/-- How a place is written in a message. -/
partial def showPl : Pl → String
  | .var _ n _ => toString n
  | .field base _ f _ => s!"{showPl base}.{f}"
  | .index base (.var _ n _) _ => s!"{showPl base}[{n}]"
  | .index base (.lit _ k) _ => s!"{showPl base}[{k}]"
  | .index base _ _ => s!"{showPl base}[…]"
  | .deref base _ => showPl base

/-- How a returned value is written in a message. -/
partial def showEx : Ex → String
  | .var _ n _ => toString n
  | .lit _ k => toString k
  | .unit => "()"
  | .ctor _ _ c p => s!"{c.getString!} {showEx p}"
  | .call fn .. => s!"{fn.getString!} …"
  | _ => "…"

/-- The first variable among `tracked` that the arguments of a call lend by exclusive
reference, with its name. -/
def lentTracked (c : Ctx) (args : List Ex) : Option String :=
  (args.filterMap fun
    | .borrow true p | .slice true p .. =>
      if c.tracked.contains p.root.2 then some (toString p.root.1) else none
    | .var id x (.slice true _) => if c.tracked.contains id then some (toString x) else none
    | _ => none).head?

/-- The first variable among `tracked` that the arguments of a call lend as an exclusive slice,
with its name. -/
def slicedTracked (c : Ctx) (args : List Ex) : Option String :=
  (args.filterMap fun
    | .slice true p .. => if c.tracked.contains p.root.2 then some (toString p.root.1) else none
    | .var id x (.slice true _) => if c.tracked.contains id then some (toString x) else none
    | _ => none).head?

/-- Whether `fn` is marked `atomic`. -/
def isAtomic (c : Ctx) (fn : Name) : Bool := (findFn? c.env fn).any (·.atomic)

mutual
/-- The point after an expression runs from `d`: a call that lends an exclusive parameter writes
it, and a result of an atomic call used here counts its write. -/
partial def expr (c : Ctx) (d : Dirt) : Ex → M Dirt
  | .var id .. => pure (d.spend id)
  | .call fn _ _ args _ => do
    if let some p := slicedTracked c args then
      if isAtomic c fn then
        throwError "`{c.fn}` is marked `atomic`, but it lends `{p}` to `{fn}` as an exclusive \
          slice, and the proof of atomicity does not read that the elements `{fn}` gives back \
          unchanged leave `{p}` as it was; lend all of `{p}` by `&mut` to a function that takes it"
    let d ← args.foldlM (expr c) d
    match lentTracked c args with
    | some p =>
      pure { d with write? := d.write? <|> some s!"the call of `{fn}`, which writes `{p}`" }
    | none => pure d
  | .borrow _ p | .read p | .len p | .replace p _ => place c d p
  | .bin _ _ a b | .checked _ _ a b | .and a b | .or a b | .elem a b _ => do
    expr c (← expr c d a) b
  | .un _ _ _ a | .minLit a .. | .proj a .. | .ctor _ _ _ a => expr c d a
  | .mk _ args => args.foldlM (expr c) d
  | .ite cnd a b _ => do
    let d ← expr c d cnd
    return (← expr c d a).join (← expr c d b)
  | .slice _ p lo hi => do expr c (← expr c (← place c d p) lo) hi
  | .lit .. | .unit => pure d

/-- The point after the indices of a place are computed. -/
partial def place (c : Ctx) (d : Dirt) : Pl → M Dirt
  | .var .. => pure d
  | .field base .. | .deref base _ => place c d base
  | .index base i _ => do expr c (← place c d base) i
end

/-- Refuse a body at whose point `d` the value `e` may be returned as `err`. -/
def refuseAt (c : Ctx) (d : Dirt) (e : Ex) (ret : Bool) : M Unit := do
  let some w := d.write? <|> d.pending.head?.map (·.2) | return
  let what := if ret then s!"`return {showEx e}`" else s!"the result `{showEx e}`"
  throwError "`{c.fn}` is marked `atomic`, but {what}, which may give `err`, can follow {w}; \
    validate before the first write, and call an atomic function last or `match` on its result"

/-- If `e` is a call of an atomic function that lends an exclusive parameter, its arguments and
the write it makes when it gives `ok`. -/
def atomicCall? (c : Ctx) : Ex → Option (List Ex × String)
  | .call fn _ _ args _ =>
    match lentTracked c args with
    | some p =>
      if isAtomic c fn && (slicedTracked c args).isNone then some (args, s!"the call of `{fn}`, which writes `{p}` when it gives `ok`")
      else none
    | none => none
  | _ => none

/-- Check a value that the function returns from the point `d`: `ok` is never `err`, a result
returned as it is excuses its own write, and any other value needs a point without writes. -/
partial def returned (c : Ctx) (d : Dirt) (e : Ex) (ret : Bool) : M Unit := do
  match e with
  | .ctor _ _ ``Millipede.Result.ok payload => discard <| expr c d payload
  | .ite cnd a b _ =>
    let d ← expr c d cnd
    returned c d a ret
    returned c d b ret
  | .var id .. =>
    if d.pending.any (·.1 == id) then
      refuseAt c { d with pending := d.pending.filter (·.1 != id) } e ret
    else refuseAt c d e ret
  | _ =>
    match atomicCall? c e with
    | some (args, _) => refuseAt c (← args.foldlM (expr c) d) e ret
    | none => refuseAt c (← expr c d e) e ret

/-- The unique ids of the variables a loop body assigns that are in scope, in the order of the
store, which is the order of the tuple the loop carries. -/
def carriedIds (c : Ctx) (body : List St) : List Nat :=
  let ids := ((Translate.assignedIn body).map (·.1)).filter c.scope.contains
  (ids.eraseDups.toArray.qsort (· < ·)).toList

mutual
/-- Check a block from the point `d`. When `tail` holds, the block's value is the function's
result. -/
partial def block (c : Ctx) (d : Dirt) (tail : Bool) : List St → M Flow
  | [] => pure { next? := some d }
  | [s] => stmt c d tail s
  | .letDecl id _ _ _ rhs :: rest => do
    let (c, d) ← letDecl c d id rhs
    block c d tail rest
  | s :: rest => do
    let f ← stmt c d false s
    let some d := f.next? | return f
    let g ← block c d tail rest
    return { g with brks := f.brks ++ g.brks, conts := f.conts ++ g.conts }

/-- Check a `let`, which may bind a reference to an exclusive parameter, the result of an atomic
call or the old value of a place it writes. -/
partial def letDecl (c : Ctx) (d : Dirt) (id : Nat) (rhs : Ex) : M (Ctx × Dirt) := do
  let c := { c with scope := id :: c.scope }
  match rhs with
  | .borrow true p =>
    let c := if c.tracked.contains p.root.2 then { c with tracked := id :: c.tracked } else c
    return (c, ← place c d p)
  | .replace p e =>
    let d ← place c (← expr c d e) p
    if c.tracked.contains p.root.2 then
      return (c, { d with write? := d.write? <|> some s!"the assignment to `{showPl p}`" })
    return (c, d)
  | _ =>
    match atomicCall? c rhs with
    | some (args, w) =>
      let d ← args.foldlM (expr c) d
      return (c, { d with pending := (id, w) :: d.pending })
    | none => return (c, ← expr c d rhs)

/-- Check one statement from the point `d`. -/
partial def stmt (c : Ctx) (d : Dirt) (tail : Bool) : St → M Flow
  | .letDecl id _ _ _ rhs => do return { next? := some (← letDecl c d id rhs).2 }
  | .assign p rhs => do
    let d ← place c (← expr c d rhs) p
    unless c.tracked.contains p.root.2 do return { next? := some d }
    return { next? := some { d with write? := d.write? <|> some s!"the assignment to `{showPl p}`" } }
  | .ite cnd t e => do
    let d ← expr c d cnd
    return (← block c d tail t).merge (← block c d tail e)
  | .loop id _ _ lo hi _ body => do
    let d ← expr c (← expr c d lo) hi
    let inner := { c with scope := id :: c.scope }
    -- the point at the head is where the entry and every iteration's end meet
    let saved ← get
    let mut head := d
    repeat
      let f ← block inner head false body
      set saved
      let head' := (f.next?.toList ++ f.conts).foldl Dirt.join head
      if head'.same head then break
      head := head'
    let carried := carriedIds c body
    let params := c.params.filterMap fun (pid, x) => (carried.idxOf? pid).map (·, x)
    let world ← if c.effectful then (blockCallees body).anyM (isEffectful ·) else pure false
    let hint : LoopHint :=
      { clean := head.clean, carried := carried.length, params, returns := hasReturn body, world,
        slices := c.slices }
    modify (·.push hint)
    let f ← block inner head false body
    return { next? := some (f.brks.foldl Dirt.join head) }
  | .brk => pure { next? := none, brks := [d] }
  | .cont => pure { next? := none, conts := [d] }
  | .ret e => do returned c d e true; return { next? := none }
  | .expr e => do
    if tail then returned c d e false; return { next? := some d }
    return { next? := some (← expr c d e) }
  | .matchEnum scrut arms => do
    -- a `match` on the result of an atomic call counts its write in the `ok` arm alone
    let (d, w?) ← match scrut, atomicCall? c scrut with
      | .var id .., _ => match d.pending.find? (·.1 == id) with
        | some (_, w) => pure ({ d with pending := d.pending.filter (·.1 != id) }, some w)
        | none => pure (d, none)
      | _, some (args, w) => pure (← args.foldlM (expr c) d, some w)
      | _, none => pure (← expr c d scrut, none)
    let flows ← arms.mapM fun (.mk ctor id _ _ body) => do
      let d := match w? with
        | some w => if ctor == ``Millipede.Result.ok then { d with write? := d.write? <|> some w }
          else d
        | none => d
      block { c with scope := id :: c.scope } d tail body
    return flows.foldl Flow.merge { next? := none }
  | .switch scrut cases dflt => do
    let d ← expr c d scrut
    let flows ← (cases.map (·.2) ++ [dflt]).mapM (block c d tail)
    return flows.foldl Flow.merge { next? := none }
  | .require _ args => do return { next? := some (← args.foldlM (expr c) d) }
end

/-- Check that the function `info` may be marked `atomic`, and check its body, whose parameters
have the unique ids `ids`. Returns the hints of its loops in the order `vcgen` meets them. -/
def check (info : LocalFn) (ids : List Nat) (body : List St) : MetaM (Array LoopHint) := do
  unless info.result matches .result .. do
    throwError "`{info.name}` is marked `atomic`, so it returns a `Result`"
  if info.params.any (·.2 matches .ref _ (.window _)) then
    throwError "`{info.name}` is marked `atomic`, so it takes no cursor, whose final window is not \
      of its parameter's type"
  let params := (ids.zip info.params).filterMap fun (id, x, ty) =>
    if ty matches .ref true _ | .slice true _ then some (id, x) else none
  let slices := info.params.filterMap fun (x, ty) => if ty matches .slice true _ then some x else none
  if params.isEmpty then
    throwError "`{info.name}` is marked `atomic`, but it has no exclusive parameter to keep"
  let env ← getEnv
  let c : Ctx :=
    { env, params, tracked := params.map (·.1), scope := ids, fn := info.name,
      effectful := info.effectful, slices }
  let (_, hints) ← (block c {} true body).run #[]
  return hints

/-- The clause of an effectful function that publishes `keeps`, as a contract over its
parameters, its result and the final values of its exclusive parameters: `Guarded.rel p p'` for
each guarded place `p` it is lent. A caller reads an effectful callee's relation from it, because
the caller's normal form reads the callee through its postcondition alone. -/
def keepsClause (info : FnDecl) : TermElabM Expr := do
  let rels ← (← guardedFinals info.params).toArray.mapM fun (_, x) =>
    `(Millipede.Guarded.rel $(mkIdent x) $(mkIdent (x.appendAfter "'")))
  let stx ← rels.pop.foldrM (init := rels.back!) fun t acc => `($t ∧ $acc)
  let primed := info.finals.map fun (x, t) => (x.appendAfter "'", t)
  elabContract (info.params ++ [(`result, info.result)] ++ primed) stx

/-- The postcondition `post` of `info`, conjoined with its clause of atomicity when it is marked
`atomic`, and then with `keepsClause` when it is effectful and publishes `keeps`. -/
def withClause (info : FnDecl) (post : Expr) : TermElabM Expr := do
  let mut clauses := #[]
  if info.atomic then clauses := clauses.push (← atomicClause info)
  if info.effectful && (← publishesKeeps info) then clauses := clauses.push (← keepsClause info)
  if clauses.isEmpty then return post
  let n := info.params.length + 1 + info.finals.length
  -- an effectful function's postcondition also takes the trace, the events and the width
  lambdaTelescope post fun vars q => do
    mkLambdaFVars vars (clauses.foldl (fun acc c => mkAnd acc (mkAppN c vars[:n]).headBeta) q)

/-- The invariant of a loop for the proof of `f.atomic`. Every iteration starts with no value
returned. When no write may have happened at the loop's head, the exclusive parameters it carries
keep their values there and when it returns `err`; otherwise it never returns `err`. -/
def invariant (hint : LoopHint) : TermElabM Term := do
  let s := mkIdent `__mp_s
  let suff := mkIdent `__mp_suff
  -- the carried variable at position `i`, of the right-nested tuple of `carried`, after the
  -- world when the loop carries it
  let shift := if hint.world then 1 else 0
  let carried := hint.carried + shift
  let proj (i : Nat) : TermElabM Term := do
    let mut t ← `(($s).2)
    for _ in [0:i] do t ← `(($t).2)
    if carried > 1 && i + 1 < carried then t ← `(($t).1)
    return t
  let eqs ← hint.params.mapM fun (i, x) => do
    let first ← if hint.slices.contains x then `(Millipede.Slice.toVector $(mkIdent x))
      else pure (mkIdent x)
    `($(← proj (i + shift)) = $first)
  let kept ← eqs.foldlM (init := ← `(True)) fun acc t => `($acc ∧ $t)
  let fresh ← `(($suff ≠ [] → ($s).1 = none))
  match hint.clean, hint.returns with
  | true, true => `(fun _ $suff $s => $fresh ∧ (($s).1 = none → $kept) ∧
      ∀ e, ($s).1 = some (Millipede.Result.err e) → $kept)
  | true, false => `(fun _ $suff $s => $fresh ∧ (($s).1 = none → $kept))
  | false, true => `(fun _ $suff $s => $fresh ∧ ∀ e, ($s).1 ≠ some (Millipede.Result.err e))
  | false, false => `(fun _ $suff $s => $fresh)

/-- Prove `f.atomic` with the automation of `mp def` and the loops' invariants of `hints`, and
return why when it is not proved. -/
def prove (info : LocalFn) (hints : Array LoopHint) : CommandElabM (Option MessageData) := do
  let decl := info.toFnDecl
  let hidden := hiddenName (← getEnv) info.name
  let tac ← liftTermElabM do
    let invs ← hints.mapM invariant
    let auto ← autoTactic decl [] info.callees (some invs)
    -- the automation of an effectful function introduces its arguments itself
    if decl.effectful then pure auto else
      `(tactic| (intro $(decl.genericIdents)* $(decl.paramIdents)*; $auto:tactic))
  tryProve (info.name ++ `atomic) (atomicStatement decl) tac (some (atomicStatement decl hidden))

/-- The tactic that proves the specification of `info` with `tac`: it splits off each clause
that `withClause` conjoined to the postcondition and that is proved as its own theorem, `f.atomic`
or an effectful function's `f.keeps`, with `Atomic.post_and` or `Effect.post_and`, so `tac` proves
the `ensures` clause alone. -/
def specTactic (info : FnDecl) (tac : TSyntax `tactic) : CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let atomic := info.atomic && (← hasTheorem (info.name ++ `atomic))
  unless info.effectful do
    unless atomic do return tac
    let atomic ← appIdents (mkCIdent (info.name ++ `atomic)) xs
    let gs := info.genericIdents
    return ← `(tactic|
      (intro $gs* $xs*; refine Millipede.Atomic.post_and ?_ $atomic; revert $gs* $xs*; $tac:tactic))
  let keeps := (← liftTermElabM (publishesKeeps info)) && (← hasTheorem (info.name ++ `keeps))
  let (ctx, meets, world, admits) :=
    (mkIdent `__mp_ctx, mkIdent `__mp_meets, mkIdent `__mp_world, mkIdent `__mp_admits)
  let args := #[ctx, meets, world] ++ xs ++ #[admits]
  -- the clause conjoined last is split off first
  let mut refines : Array (TSyntax `tactic) := #[]
  if keeps then
    let keeps ← appIdents (mkCIdent (info.name ++ `keeps)) args
    refines := refines.push (← `(tactic| refine Millipede.Effect.post_and ?_ $keeps))
  if atomic then
    let atomic ← appIdents (mkCIdent (info.name ++ `atomic)) args
    refines := refines.push (← `(tactic| refine Millipede.Effect.post_and ?_
      (fun __mp_hpre __mp_r __mp_hr =>
        Millipede.Triple.post_of_eq_some __mp_r $atomic (fun _ => __mp_hpre) __mp_hr)))
  if refines.isEmpty then return tac
  `(tactic| (intro $args*; $refines;*; revert $args*; $tac:tactic))

end Millipede.Meta.Atomic
