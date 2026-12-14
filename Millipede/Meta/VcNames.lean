module

public import Millipede.Meta.LoopInvariant
public import Millipede.Meta.Registry
public meta import Millipede.Meta.Registry
public meta import Lean

/-!
# Proof obligations named by where they come from

`vcgen` numbers the goals it leaves, `vc1`, `vc2` and so on, in the order it meets them, so a
proof that addresses a goal by its number breaks when an edit of the body adds or removes a goal
before it. The tactic `mp_vcgen` runs `vcgen` on the specification of the function being proved
and then names each goal by where it comes from:

- `loop_limit`, `loop_entry`, `loop_step` and `loop_exit` for the four parts of the proof of a
  loop with an `invariant` clause, followed by the loop's counter when it has a name, as in
  `loop_step.i`, and for the code after a loop, which the invariant at its exit must establish;
- `pre` followed by a callee's name, as in `pre.Millipede.Lib.Vec.get`, for a callee's
  precondition at a call;
- `obligation`, followed by the part of a loop's proof it falls in, for an obligation of a partial
  operation, such as an index in range, which the automation usually discharges;
- `post` for the postcondition of a function reached outside any loop.

The name goes on with the branches of `match` and `if` that the goal's path takes, in order, so
`post.find_err.then.insert_ok` is the postcondition reached through the arm `err` of a `match` on
a call of `find`, the branch `then` of an `if`, and the arm `ok` of a `match` on a call of
`insert`.

A goal of a loop's proof also has its hypotheses named: in `loop_step`, the counter values done
and left by the names the clause binds, the counter by its own name, the fact that splits the
range `hsplit`, the carried state by the primed names of its variables with `result` first, and
the invariant `hinv`. In `loop_exit` the state and the invariant are named the same way.

Every goal also has the hypotheses that the source names. A callee's postcondition is named after
the callee, so a call of `Map.find` gives `h_find`, and the equation of a `match` arm or the test
of an `if` is named after its branch, as `h_find_ok` or `h_then`. The test is read as the
proposition it decides, so `if i < n` gives `h_then : i < n`. The function's own precondition is
`h_pre`. A name that comes again on one path is numbered from its second time on, as `h_find_2`,
so an edit changes a goal's names only when it adds a call of the same callee or a branch of the
same name ahead of them on that path. A goal whose hypotheses contradict each other outright, such
as the failure of a bound that a branch's test gives, is closed.

Lean's `case loop_step => tac` addresses the first goal of a name, as it does any tag, and
`mp_case loop_step => tac` runs `tac` on every goal of the name, since one part of a loop's proof
gives a goal for each path through the body. A name addresses the goals whose names begin or end
with it, so a prefix addresses a part and the branches below it, and a suffix the end of a path.
-/

@[expose] public meta section

namespace Millipede.Meta.VcNames

open Lean Meta Elab Tactic

/-- The name that the string literal `e` spells, with the empty string for no name. -/
def nameOf? (e : Expr) : Option Name :=
  match e with
  | .lit (.strVal s) => some (if s.isEmpty then .anonymous else .mkSimple s)
  | _ => none

/-- The names that the literal list `e` of strings spells. -/
partial def namesOf? (e : Expr) : Option (List Name) :=
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => some []
  | (``List.cons, #[_, h, t]) => do return (← nameOf? h) :: (← namesOf? t)
  | _ => none

/-- A hypothesis `Loop.Origin names kind` taken apart: the names of the loop's goals and
hypotheses and the part of its proof. This is data. -/
structure Origin where
  /-- the hypothesis -/
  decl : LocalDecl
  /-- the binder name for the counter values done -/
  pref : Name
  /-- the binder name for the counter values left -/
  suff : Name
  /-- the counter's name -/
  counter : Name
  /-- the names of the parts of the carried state -/
  state : List Name
  /-- the part of the loop's proof -/
  kind : Name

/-- The hypothesis `d` taken apart, if it is a `Loop.Origin`. -/
def originOf? (d : LocalDecl) : Option Origin := do
  let (``Millipede.Loop.Origin, #[names, kind]) := d.type.getAppFnArgs | none
  let (``Millipede.Loop.Names.mk, #[pref, suff, counter, state]) := names.getAppFnArgs | none
  return { decl := d, pref := ← nameOf? pref, suff := ← nameOf? suff, counter := ← nameOf? counter,
           state := ← namesOf? state, kind := ← nameOf? kind }

/-- The hypothesis `d` with the name of its branch, if it is a `Branch.Taken`. -/
def takenOf? (d : LocalDecl) : Option (LocalDecl × String) :=
  match d.type.getAppFnArgs with
  | (``Millipede.Branch.Taken, #[.lit (.strVal s)]) => some (d, s)
  | _ => none

/-- The name of the goals that fall in the part `o` of a loop's proof. -/
def Origin.tag (o : Origin) : Name := o.kind ++ o.counter

/-- Give the hypotheses that follow the label `o` in `goal` their names: in `loop_step` the counter
values done, the counter, the values left and the split of the range, then in `loop_step` and
`loop_exit` the parts of the carried state, when as many follow as the loop carries, and the
invariant. -/
def nameHyps (goal : MVarId) (o : Origin) : MetaM MVarId := goal.withContext do
  let after := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
    d.index > o.decl.index && !d.isImplementationDetail
  let counter := if o.counter.isAnonymous then `cur else o.counter
  let (lead, rest) := if o.kind == `loop_step then
      ([o.pref, counter, o.suff, `hsplit], after.extract 4 after.size)
    else if o.kind == `loop_exit then ([], after)
    else ([], #[])
  let mut goal := goal
  for (d, n) in after.toList.zip lead do goal ← goal.rename d.fvarId n
  if o.kind != `loop_step && o.kind != `loop_exit then return goal
  -- the parts of the state come before the first proposition, which is the invariant
  let props ← rest.mapM fun d => isProp d.type
  let parts := (rest.zip props).toList.takeWhile (!·.2) |>.map (·.1)
  -- a loop that carries no variable carries `()`, which has no name
  let state := parts.filter fun d => !(d.type.isConstOf ``PUnit || d.type.isConstOf ``Unit)
  if state.length == o.state.length then
    for (d, n) in state.zip o.state do goal ← goal.rename d.fvarId n
  if let some inv := rest[parts.length]? then goal ← goal.rename inv.fvarId `hinv
  return goal

/-- The Millipede function whose contract part `part`, `Pre` or `Post`, the proposition `ty` is. -/
def contractOf? (env : Environment) (part : String) (ty : Expr) : Option Name :=
  match ty.getAppFn with
  | .const c _ => if c.isStr && c.getString! == part && (findFn? env c.getPrefix).isSome
      then some c.getPrefix else none
  | _ => none

/-- The hypothesis `h` read as `p` or `¬p` when it is the test of an `if`, `decide p = true` or its
negation, so that a proof uses it as it stands. -/
def readTest (goal : MVarId) (name : Name) : MetaM MVarId := goal.withContext do
  let some h := (← getLCtx).findFromUserName? name | return goal
  let ty ← instantiateMVars h.type
  let t := ty.not?.getD ty
  let some (_, d, .const ``Bool.true _) := t.eq? | return goal
  let (``decide, #[p, inst]) := d.getAppFnArgs | return goal
  let eq ← mkAppOptM ``decide_eq_true_eq #[p, inst]
  let (ty', eq) ← if ty.isAppOf ``Not then pure (mkNot p, ← mkCongrArg (mkConst ``Not) eq)
    else pure (p, eq)
  return (← goal.replaceLocalDecl h.fvarId ty' eq).mvarId

/-- Name the hypotheses of `goal` by the source, in the order of the path: a callee's
postcondition `h_find` after the callee `Map.find`, the equation of a `match` arm or the test of
an `if` after its branch, as `h_find_ok` or `h_then`, and the function's own precondition `h_pre`.
A name that comes again on the path is numbered from its second time, as `h_find_2`. The names
of the branches' conditions are returned with the goal. -/
def nameSourceHyps (goal : MVarId) (decls : Array LocalDecl) : MetaM (MVarId × Array Name) := do
  let env ← getEnv
  let mut goal := goal
  let mut seen : Std.HashMap String Nat := {}
  let mut tests := #[]
  -- the last proposition met, which a branch's label follows when it is the branch's condition
  let mut last : Option LocalDecl := none
  for d in decls do
    let ty ← instantiateMVars d.type
    let cond := last.filter fun (l : LocalDecl) => l.type.isAppOf ``Eq || l.type.isAppOf ``Not
    let base? := if let some (_, b) := takenOf? d then cond.map (b, ·)
      else if let some c := contractOf? env "Post" ty then some (c.getString!, d)
      else if (contractOf? env "Pre" ty).isSome && !seen.contains "pre" then some ("pre", d)
      else none
    if let some (base, h) := base? then
      let k := seen.getD base 0 + 1
      seen := seen.insert base k
      let name := Name.mkSimple (if k == 1 then s!"h_{base}" else s!"h_{base}_{k}")
      goal ← goal.rename h.fvarId name
      if (takenOf? d).isSome then tests := tests.push name
    let prop ← isProp ty
    last := if (takenOf? d).isSome then none
      else if prop && (originOf? d).isNone then some d else last
  return (goal, tests)

/-- Name the goal `goal` by where it comes from, name the hypotheses of each loop it falls in and
those the source names, and take away the labels and the trivial hypotheses that `vcgen`
leaves. -/
def nameGoal (goal : MVarId) : MetaM MVarId := goal.withContext do
  let env ← getEnv
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let origins := decls.filterMap originOf?
  let target ← instantiateMVars (← goal.getType)
  let failure := (← whnfR target).isAppOf ``Lean.Order.bot || target.isConstOf ``False
  let callee? := contractOf? env "Pre" target
  let place := (origins.back?.map (·.tag)).getD .anonymous
  let kind := if failure then `obligation ++ place
    else if let some c := callee? then `pre ++ c
    else if origins.isEmpty then `post else place
  -- the branches taken, in the order the program takes them
  let taken := decls.filterMap takenOf?
  let tag := taken.foldl (fun t (_, n) => t.str n) kind
  let (goal, tests) ← nameSourceHyps goal decls
  let mut goal := goal
  -- the hypotheses of an outer loop are named first, so an inner loop's shadow them
  for o in origins do goal ← nameHyps goal o
  for o in origins do goal ← goal.clear o.decl.fvarId
  for (d, _) in taken do goal ← goal.clear d.fvarId
  for d in decls do
    if (← instantiateMVars d.type).isAppOf ``Lean.Order.top then goal ← goal.tryClear d.fvarId
  for t in tests do goal ← readTest goal t
  goal.setTag tag
  return goal

/-- `mp_name_vcs` names each goal by where it comes from, after `vcgen`. -/
elab "mp_name_vcs" : tactic => do
  let goals ← getUnsolvedGoals
  let named ← goals.mapM fun g => liftMetaM (nameGoal g)
  setGoals named
  -- the pairs that `vcgen` builds of the state's parts are read by their parts, and a goal whose
  -- hypotheses contradict each other, such as a branch's test and a bound's failure, is closed
  let mut out := #[]
  for g in named do
    setGoals [g]
    evalTactic (← `(tactic| try dsimp only at *))
    evalTactic (← `(tactic| all_goals try contradiction))
    out := out ++ (← getUnsolvedGoals)
  setGoals out.toList

/-- `mp_vcgen [lemmas]` proves the specification of the function that `mp prove` proves by
`vcgen`, with its body, precondition and postcondition unfolded and the extra `lemmas`, and names
each goal left by where it comes from and its hypotheses by the source. The parameters are
introduced under their names. A loop's static bound, which is a fact about numbers, is discharged,
and so is a goal whose hypotheses contradict each other. -/
syntax (name := mpVcgen) "mp_vcgen" (" [" term,* "]")? : tactic

@[tactic mpVcgen] def evalMpVcgen : Tactic := fun stx => do
  let extra : Array Term := match stx[1].getOptional? with
    | some s => s[1].getSepArgs.map (⟨·⟩)
    | none => #[]
  liftMetaTactic fun g => do
    let (_, g) ← g.introNP (getIntrosSize (← g.getType))
    return [g]
  let target ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  -- the function is the one whose precondition the specification states
  let some fn := (target.find? (contractOf? env "Pre" · |>.isSome)).bind (contractOf? env "Pre")
    | throwError "`mp_vcgen` proves the specification of a Millipede function"
  let body : Term := mkCIdent (hiddenName env fn)
  let args ← (#[body, mkCIdent (fn ++ `Pre), mkCIdent (fn ++ `Post),
      mkCIdent ``Millipede.Branch.arm_spec] ++ extra).mapM fun t =>
    `(Lean.Parser.Tactic.simpLemma| $t:term)
  -- a branch is read through `Branch.arm_spec`, which labels its goals, rather than unfolded
  let erase ← `(Lean.Parser.Tactic.simpErase| -$(mkCIdent ``Millipede.Branch.arm):ident)
  let args := args.push ⟨erase.raw⟩
  evalTactic (← `(tactic| vcgen [$args,*]))
  evalTactic (← `(tactic| mp_name_vcs))
  -- a loop's bound is a fact about numbers that the range's bounds give
  let mut out := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    if (`loop_limit).isPrefixOf (← g.getTag) then
      evalTactic (← `(tactic| try (simp only [Millipede.Scalar.toNat_usize,
        Millipede.Scalar.toNat_u64, Millipede.Scalar.toNat_u8] <;> omega)))
    out := out ++ (← getUnsolvedGoals)
  setGoals out.toList

/-- Whether the goal named `tag` answers to `name`: it has that name, or the name is a prefix or a
suffix of it, as Lean's `case` finds a goal by its tag. -/
def answers (name tag : Name) : Bool :=
  name == tag || name.isPrefixOf tag || name.isSuffixOf tag

/-- `mp_case n₁ n₂ … => tac` runs `tac` on every goal named `n₁`, `n₂` and so on, as `case`
runs it on the first, and fails when no goal has one of the names, listing the names the goals
have. -/
syntax (name := mpCase) "mp_case " (ppSpace ident)+ " => " tacticSeq : tactic

@[tactic mpCase] def evalMpCase : Tactic := fun stx => do
  let names := stx[1].getArgs.map (·.getId)
  let tac : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[3]⟩
  let mut kept := #[]
  let mut found := false
  for g in ← getUnsolvedGoals do
    if names.any (answers · (← g.getTag)) then
      found := true
      setGoals [g]
      evalTactic (← `(tactic| ($tac)))
      kept := kept ++ (← getUnsolvedGoals)
    else kept := kept.push g
  unless found do
    let tags ← kept.mapM (·.getTag)
    throwError "no goal is named {names.toList}; the goals are named {tags.toList.eraseDups}"
  setGoals kept.toList

end Millipede.Meta.VcNames
