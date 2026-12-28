module

public import Millipede.Meta.Proofs
public meta import Millipede.Meta.Proofs

/-!
# `f.keeps`, the guards and the relation of a program's steps

`mp def` proves `f.keeps` of each function that is lent a guarded place and writes no frozen
field, with `keepsTactic`. The proof is one run of `vcgen` over a partial-correctness triple, whose
loop invariant relates every carried value of a lent place's type to the place's first value, as
does each join after an `if`, and `grind` then reads each pure callee's `keeps` at a call, a
generic one's at the instance called. An effectful function's proof reads its effectful callees
as the proof of its specification does, through the triples of their specifications, whose
postconditions hold their relations, and its arguments fit its signature and meet its
precondition, which those triples need. It reads its pure callees through their specifications
too, and what an effectful callee gives back fits the callee's signature, `Data.Admitted`, so a
later call's precondition and admission follow from what earlier calls ensure.

Those facts also hold after a join and in a loop. A join gives the code after it the hypothesis
that names its result, from which `grind` reads what the calls in its branches ensure, and in an
effectful function the join and every loop that calls the world carry the admission of what they
give back, `Guard.Admits`. A loop with an `invariant` clause carries the clause beside the
relation in an effectful function, so a call in the loop or after it may rely on the clause. A
step may therefore call an effectful function after an `if` or in a loop.

The functions `guardOps`, `guardTransitions` and `guardFields` make what `mp guard` declares: the
instance `Guarded T` and the equation `T.guarded_rel`, which `grind` unfolds the relation with, and
for a type with operations each operation's `keeps`, proved from its contract. `programRelation`
refuses a `step` that writes a frozen field, and when the root is guarded and `step` has a normal
form it publishes `p.StepKeeps`, the relation between the root before and after a step, which
`Steps.recall` carries across any number of steps, or `Runs.recall` for a step that calls the
world.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- The tactic that proves `f.keeps`, stated of the definition that holds `f`'s body: a
partial-correctness triple by `vcgen`, whose invariant for each of the `loops` loops without a
clause relates each carried value of a guarded parameter's type to that parameter, then `grind`.
A loop with a clause is read with `Guard.runWith_tracks`, which adds the clause, in an effectful
function, or with `Guard.runWith_forget`, which adds the clause without its conjuncts that name
the events, when `forget` says each such loop calls the world, and with `Guard.runWith_only`,
which drops the clause, in a pure function. A call of a pure
callee that publishes `keeps` is read with it and any other pure call with the triple that
promises nothing, except that an effectful function reads a pure callee with a specification
through its postcondition as well. An effectful function's calls of the world are read with the
triples its specification's proof uses, whose postconditions hold an effectful callee's relation,
and their preconditions are the obligations that this proof shares with that one. -/
def keepsTactic (info : FnDecl) (loops : Nat) (callees : List Name) (forget : Bool)
    (autoMuts : List (Array (Name × List Name)) := []) :
    TermElabM (TSyntax `tactic) := do
  let env ← getEnv
  let f := mkCIdent (hiddenName env info.name)
  let xs := info.params.toArray.map fun (x, _) => mkIdent x
  let width ← `($(mkIdent `__mp_ctx).width)
  let guardedNames := (← guardedFinals info.params).toArray.map fun (_, x) => mkIdent x
  -- each pure callee as a triple that `vcgen` reads at a call, and its `keeps` for `grind`
  let mut haves : Array (TSyntax `tactic) := #[]
  let mut specs : Array Ident := #[]
  let mut grindArgs : Array (TSyntax ``Lean.Parser.Tactic.grindParam) := #[]
  for c in callees.eraseDups do
    let some d := findFn? env c | continue
    if d.effectful then continue
    let ys := (Array.range d.params.length).map fun i => mkIdent (.mkSimple s!"__mp_y{i}")
    -- a generic callee's parameters are bound first, as its statements bind them
    let gs := d.genericIdents
    let gBinders ← d.generic.toArray.mapM fun (g, param) => do
      let ty ← if param matches .size _ then `(Nat) else `(Type)
      `(Lean.Parser.Term.funBinder| ($(mkIdent g) : $ty))
    -- the type of a generic callee's parameter names its parameters, which its use infers
    let binders ← (ys.zip d.params.toArray).mapM fun (y, (_, ty)) => do
      if d.generic.isEmpty then `(Lean.Parser.Term.funBinder| ($y : $(← ty.lean)))
      else `(Lean.Parser.Term.funBinder| $y:ident)
    let binders := gBinders ++ binders
    let app ← `(@$(mkCIdent c) $gs* $ys*)
    let keeps? ← if env.contains (c ++ `keeps) then
        let keeps := mkCIdent (c ++ `keeps)
        grindArgs := grindArgs.push (← `(Lean.Parser.Tactic.grindParam| → $keeps:ident))
        pure (some (← `(@$keeps $gs* $ys*)))
      else pure none
    -- an effectful function reads a pure callee's postcondition too, which a later call's
    -- precondition may need
    let contract := info.effectful && d.generic.isEmpty && env.contains (c ++ `spec) &&
      env.contains (c ++ `pre_of_isSome)
    let proof ← match contract, keeps? with
      | true, _ =>
        let holds ← keeps?.getDM `(fun _ _ => trivial)
        `(Millipede.Guard.triple_of_spec ($(mkCIdent (c ++ `spec)) $ys*)
          ($(mkCIdent (c ++ `pre_of_isSome)) $ys*) $holds)
      | false, some keeps => `(Millipede.Guard.triple_of_post $keeps)
      | false, none => `(Millipede.Guard.triple_true (x := $app))
    let h := mkIdent (.mkSimple s!"__mp_call{specs.size}")
    let value ← if ys.isEmpty then pure proof else `(fun $binders* => $proof)
    haves := haves.push (← `(tactic| have $h := $value))
    specs := specs.push h
  -- the partial operations of the body, which `grind` unfolds in the facts about joins
  let used := ((env.find? (hiddenName env info.name)).bind (·.value?)).map (·.getUsedConstants)
  let ops ← (used.getD #[]).filterM fun n =>
    return (`Millipede.Op).isPrefixOf n && (← getReducibilityStatus n) != .reducible
  for n in ops ++ #[``Option.bind_eq_some_iff, ``Option.pure_def] do
    grindArgs := grindArgs.push (← `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident))
  -- each join is read with `Guard.bind_ite_tracks`, or `Guard.bindJoin_tracks` when it calls the
  -- world, which track the places lent together
  let lent := (← guardedFinals info.params).toArray.map fun (_, x) => mkIdent x
  let places ← lent.pop.foldrM (init := lent.back!) fun x acc => `(Millipede.Guard.Both.mk $x $acc)
  let join := mkIdent `__mp_join
  haves := haves.push (← `(tactic| have $join := @Millipede.Guard.bind_ite_tracks _ $places))
  -- a join or a loop that calls the world tracks the width too, so what it carries is admitted
  let tracked ← if info.effectful then `(Millipede.Guard.Both.mk $width $places) else pure places
  -- a loop with an `invariant` clause carries the clause too in an effectful function, whose
  -- proof has the precondition the clause may need, and the places alone in a pure one
  let loopRule := mkIdent `__mp_loop
  -- the clause of a loop that calls the world loses its conjuncts that name the events, which no
  -- precondition needs, when `forget` says every such loop calls the world
  let rule := if forget then ``Millipede.Guard.runWith_forget
    else if info.effectful then ``Millipede.Guard.runWith_tracks
    else ``Millipede.Guard.runWith_only
  haves := haves.push (← `(tactic| have $loopRule := @$(mkCIdent rule) _ $tracked))
  let loopAutoRule := mkIdent `__mp_loopAuto
  haves := haves.push (← `(tactic| have $loopAutoRule := @Millipede.Guard.runAuto_tracks _ $tracked))
  let mut joins := #[f, join, loopRule, loopAutoRule]
  -- an effectful function reads its calls of the world as its specification's proof does
  let mut setup : Array (TSyntax `tactic) := #[]
  let gs := info.genericIdents
  let mut intro ← if xs.isEmpty && gs.isEmpty then `(tactic| skip) else `(tactic| intro $gs* $xs*)
  let mut finish : Array (TSyntax `tactic) := #[]
  if info.effectful then
    let joinFx := mkIdent `__mp_joinFx
    haves := haves.push (← `(tactic| have $joinFx := @Millipede.Guard.bindJoin_tracks _ $tracked))
    joins := joins.push joinFx
    let (fxSetup, _, fxIds, fxFacts) ← effectHyps info callees
    -- what the calls inside a join ensure, read from the hypothesis that names the join's result
    let (postHaves, postParams) ← joinFacts info callees
    haves := haves ++ postHaves
    -- the last parameters are the callees' facts, and the others, the operations, are given above
    grindArgs := grindArgs ++ fxFacts ++ postParams.extract (postParams.size - postHaves.size)
    let admitArgs ← admitLemmas info callees
    let (ctx, meets, world) := (mkIdent `__mp_ctx, mkIdent `__mp_meets, mkIdent `__mp_world)
    let (admits, pre) := (mkIdent `__mp_admits, mkIdent `__mp_pre)
    setup := #[← `(tactic| mp_admitted_args),
      ← `(tactic| try simp (disch := mp_admits_disch) only [$admitArgs,*] at $admits:ident)] ++
      fxSetup
    joins := joins ++ fxIds
    intro ← `(tactic| intro $ctx $meets $world $xs* $admits $pre)
    -- what the calls gave back is admitted by hypotheses that the conjunctions hold
    -- the world after a loop is the world before it followed by events, as the clause says
    let worldArgs ← simpArgs worldLemmas
    finish := #[← `(tactic| all_goals mp_split_hyps),
      ← `(tactic| all_goals (try simp only [↓ List.append_assoc, $worldArgs,*])),
      ← `(tactic| all_goals (try simp (disch := mp_admits_disch) only [$admitArgs,*]))]
    -- the precondition and the contracts of the callees, whose postconditions hold their relations
    let contracts := (info.name ++ `Pre) :: callees.eraseDups.flatMap fun c =>
      [c ++ `Pre, c ++ `Post].filter env.contains
    for n in contracts do
      grindArgs := grindArgs.push (← `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident))
  let eraseWith ← `(Lean.Parser.Tactic.simpErase| -$(mkCIdent ``Millipede.Loop.runWith_spec):ident)
  let eraseAuto ← `(Lean.Parser.Tactic.simpErase| -$(mkCIdent ``Millipede.Loop.runAuto_spec):ident)
  let vcArgs := (← (joins ++ specs).mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident))
    |>.push ⟨eraseWith.raw⟩ |>.push ⟨eraseAuto.raw⟩
  let autoLoopTacs ←
    if loops == 0 then pure #[]
    else
      let mutsLit := Syntax.mkStrLit (encodeAutoLoopMuts autoMuts)
      let worldsLit := Syntax.mkStrLit ""
      pure #[← `(tactic| mp_auto_loops $f:ident $mutsLit:str $worldsLit:str [$guardedNames,*])]
  let vc ← `(tactic| vcgen [$vcArgs,*])
  let grind ← `(tactic| grind (abstractProof := true) [$grindArgs,*])
  let finishGrind ←
    if paramsHaveSetters env info.params then
      let structs := info.params.foldl (init := #[]) fun acc (_, ty) => collectStructDecls env ty acc
      let rels := structs.filterMap fun d =>
        if env.contains (d ++ `guarded_rel) then some (d ++ `guarded_rel) else none
      let dsimpIds ← simpArgs (rels.push ``Millipede.Meta.setterProj)
      `(tactic| (try dsimp only [$dsimpIds,*] at *) <;> $grind:tactic)
    else
      pure grind
  let tacs := #[intro, ← `(tactic| refine Millipede.Guard.post_of_triple ?_)] ++ setup ++ haves ++
    autoLoopTacs ++ #[vc,
      ← `(tactic| all_goals
        (try simp only [Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds, and_true,
          true_and] at *))] ++ finish ++
    #[← `(tactic| all_goals $finishGrind:tactic)]
  `(tactic| mp_first_error ($tacs;*))

/-- The loops of a block with an `invariant` clause, each with whether its body calls an effectful
function, as a loop that carries the world does. -/
partial def clauseWorlds (b : List St) : MetaM (List Bool) :=
  b.foldlM (init := []) fun acc st => do
    let loops ←
      match st with
      | .ite _ t e =>
        pure ((← clauseWorlds t) ++ (← clauseWorlds e))
      | .loop _ name _ _ _ _ body =>
        let inner ← clauseWorlds body
        if LoopClause.hasClause name then
          pure ((← (blockCallees body).anyM isEffectful) :: inner)
        else
          pure inner
      | .matchEnum _ arms =>
        arms.foldlM (init := []) fun acc (.mk _ _ _ _ body) => do
            return acc ++ (← clauseWorlds body)
      | _ =>
        pure []
    return acc ++ loops

/-- The parameters lent by `&mut` whose types hold guarded data without a guard of their own. -/
def unguardedParams (info : FnDecl) : MetaM (List (Name × MTy)) :=
  info.params.filterM fun (_, ty) => do
    let .ref true target := ty | return false
    return (← guardKind target) == .holds

/-- The tactic that proves `f.keeps` of an effectful function directly from `f.spec`, when
`Atomic.withClause` conjoined `keepsClause` into `f.Post`. -/
def keepsFromSpecTactic (info : FnDecl) : TermElabM (TSyntax `tactic) := do
  let (ctx, meets, world) := (mkIdent `__mp_ctx, mkIdent `__mp_meets, mkIdent `__mp_world)
  let (admits, pre, r, hr) :=
    (mkIdent `__mp_admits, mkIdent `__mp_pre, mkIdent `__mp_r, mkIdent `__mp_hr)
  let (post, postH) := (mkCIdent (info.name ++ `Post), mkIdent `__mp_post)
  let xs := info.paramIdents
  let spec ← appIdents (mkCIdent (info.name ++ `spec)) (#[ctx, meets, world] ++ xs ++ #[admits])
  `(tactic| (
    intro $ctx $meets $world $xs* $admits $pre $r $hr
    obtain ⟨_, _, $postH⟩ := Millipede.Triple.post_of_eq_some $r $spec (fun _ => $pre) $hr
    dsimp only [$post:ident] at $postH:ident
    exact ($postH).2))

/-- Prove `f.keeps` of a function that publishes it, after `mp def` has checked its body, or say
why it is not proved. A function lent a place whose type holds guarded data but has no guard of its
own is refused, since nothing could state what it keeps. When `f` is effectful and `f.spec` is
already proved, `f.keeps` is derived directly from `f.spec` via `keepsFromSpecTactic`, falling back
to `keepsTactic` if `f.Post` does not already imply it. -/
def proveKeeps (info : FnDecl) (body : List St) : CommandElabM (Option MessageData) := do
  if let (x, ty) :: _← liftTermElabM (unguardedParams info) then
    throwError "the type of `{x}`, {ty.display}, holds guarded data, so it needs a guard of its \
      own, `mp guard`, which says how its values are related"
  unless ← liftTermElabM (publishesKeeps info) do
    return none
  if info.effectful && (← hasTheorem (info.name ++ `spec)) then
    let specTac ← liftTermElabM (keepsFromSpecTactic info)
    if (← tryProve (info.name ++ `keeps) (keepsStatementOf info) specTac).isNone then
      return none
  let loops := (← liftTermElabM (loopWorlds false body)).length
  let autoMuts ← liftTermElabM (collectAutoLoopMuts body)
  let clauses ← liftTermElabM (clauseWorlds body)
  -- a function whose loops with clauses all call the world reads them without their events
  let forget := info.effectful && !clauses.isEmpty && clauses.all id
  let tac ← liftTermElabM (keepsTactic info loops (blockCallees body) forget autoMuts)
  let hidden := hiddenName (← getEnv) info.name
  tryProve (info.name ++ `keeps) (keepsStatementOf info) tac (some (keepsStatementOf info hidden))

/-! ## `mp guard` -/

/-- The Millipede type of the type constant `ty`. -/
def guardedTy (id : Ident) : CommandElabM (Name × MTy) := do
  let c ← liftCoreM (realizeGlobalConstNoOverload id)
  let ty ← liftTermElabM (withRef id (mtyAt id (mkConst c)))
  unless ty matches .struct .. | .enum .. do
    throwErrorAt id "a guard covers a structure or an enum declared with `deriving Data`"
  if let some e := ty.guardType? then
    if (← liftTermElabM (instanceOf? ``Millipede.Guarded #[e])).isSome then
      throwErrorAt id "`{c}` already has a guard"
  return (c, ty)

/-- Declare the guard of an enum whose places move along the transition relation `step`. -/
def guardTransitions (c : Name) (step : Ident) : CommandElabM Unit := do
  let t := mkCIdent c
  let inst := rootIdent (c ++ `guardTransitions)
  let guarded := rootIdent (c ++ `guarded)
  let relEq := rootIdent (c ++ `guarded_rel)
  let reach := rootIdent (c ++ `reach_step)
  elabGenerated
      (←
        `(
public instance $inst:ident : Millipede.Guard.Transitions $t :=
⟨$step⟩))
  elabGenerated
      (←
        `(
public instance $guarded:ident : Millipede.Guarded $t :=
Millipede.Guard.reachGuarded $step))
  elabGenerated
      (←
        `(
@[grind =]
public theorem $relEq (a b : $t) : Millipede.Guarded.rel a b = Millipede.Guard.Reach $step a b :=
rfl))
  elabGenerated
      (←
        `(
@[grind →]
public theorem $reach {a b : $t} (s : $step a b) : Millipede.Guard.Reach $step a b :=
.tail (.refl a) s))
  elabGenerated
      (←
        `(
attribute [grind] $step:ident))

/-- Declare the guard of a type that changes only through the operations `ops`, along `rel`, and
prove each operation's `keeps` from its contract. -/
def guardOps (c : Name) (rel : Term) (ops : Array Ident) : CommandElabM Unit := do
  let t := mkCIdent c
  let guarded := rootIdent (c ++ `guarded)
  let relEq := rootIdent (c ++ `guarded_rel)
  elabGenerated
      (←
        `(
public instance $guarded:ident : Millipede.Guarded $t where
rel := $rel
refl := by
  intro a; grind
trans := by
  intro a b c h₁ h₂; grind))
  elabGenerated
      (←
        `(
@[grind =]
public theorem $relEq (a b : $t) : Millipede.Guarded.rel a b = ($rel) a b :=
rfl))
  let leaf := rootIdent (c ++ `guardLeaf)
  elabGenerated
      (←
        `(
public instance $leaf:ident : Millipede.Guard.Leaf $t :=
⟨⟩))
  for op in ops do
    let some decl ←
      liftCoreM (resolveFn? op) | throwErrorAt op "`{op.getId}` is not a Millipede function"
    unless (findLocal? (← getEnv) decl.name).isSome do
      throwErrorAt op "`{decl.name}` is defined in another module; an operation is defined in the \
        module of its guard"
    unless ← liftTermElabM (publishesKeeps decl) do
      throwErrorAt op "`{decl.name}` is not lent a `{c}` by `&mut`, or has effects"
    -- the operation's contract implies the relation, as `grind` reads it
    let ys := decl.params.toArray.map fun (x, _) => mkIdent x
    let spec ← appIdents (mkCIdent (decl.name ++ `spec)) ys
    let preOf ← appIdents (mkCIdent (decl.name ++ `pre_of_isSome)) ys
    let post := mkCIdent (decl.name ++ `Post)
    -- `grind` reads no hypothesis whose name starts with `__`
    let (r, h, hp) := (mkIdent `__mp_r, mkIdent `__mp_h, mkIdent `mp_post)
    let tacs :=
      #[← `(tactic| intro $ys* $r $h),
        ← `(tactic| have $hp :=Millipede.Triple.post_of_eq_some $r $spec $preOf $h),
        ← `(tactic| simp only [$post:ident] at $hp:ident), ← `(tactic| grind)]
    let tac ← `(tactic| ($tacs;*))
    if let some msg← tryProve (decl.name ++ `keeps) (keepsStatement decl) tac then
      throwErrorAt
          op m!"{msg}\nAn operation's `ensures` clause states how it changes the place, \
        and the guard's relation follows from it."
          

/-- Declare the guard of a structure, related field by field: each guarded field by its own
relation, and each frozen field of `frozen` by equality. -/
def guardFields (c : Name) (ty : MTy) (frozen : Array Ident) : CommandElabM Unit := do
  let .struct _ fields := ty | throwError "a guard of fields covers a structure"
  let frozenNames := frozen.map (·.getId)
  for f in frozen do
    unless fields.any (·.1 == f.getId) do
      throwErrorAt f "`{c}` has no field `{f.getId}`"
  -- each conjunct of the relation, with its proofs of reflexivity and of transitivity
  let mut conjuncts : Array (Term × Bool) := #[]
  for (f, fty) in fields do
    let field := mkIdent f
    let kind ← liftTermElabM (guardKind fty)
    if frozenNames.contains f then
      unless kind == .free do
        throwError "the frozen field `{f}` holds guarded data"
      conjuncts := conjuncts.push (← `(a.$field:ident = b.$field:ident), false)
    else if kind == .holds then
      throwError "the field `{f}` of type {fty.display} holds guarded data, so its type needs a \
        guard of its own, `mp guard`"
    else if kind != .free then
      conjuncts := conjuncts.push (← `(Millipede.Guarded.rel a.$field:ident b.$field:ident), true)
  if conjuncts.isEmpty then
    throwError "`{c}` has no guarded or frozen field, so it needs no guard"
  let n := conjuncts.size
  let rel ← conjuncts.pop.foldrM (init := conjuncts.back!.1) fun (p, _) acc => `($p ∧ $acc)
  -- the `k`th of `n` conjuncts of `h`
  let part (h : Ident) (k : Nat) : TermElabM Term := do
    let mut t : Term := h
    for _ in [0:k] do
      t ← `(($t).2)
    if k + 1 < n then
      `(($t).1)
    else
      pure t
  let refls ←
    liftTermElabM <|
        conjuncts.mapM fun (_, guarded) => if guarded then `(Millipede.Guarded.refl _) else `(rfl)
  let h₁ := mkIdent `h₁
  let h₂ := mkIdent `h₂
  let transs ←
    liftTermElabM <|
        (conjuncts.zipIdx).mapM fun ((_, guarded), k) => do
          if guarded then
            `(Millipede.Guarded.trans $(← part h₁ k) $(← part h₂ k))
          else
            `(Eq.trans $(← part h₁ k) $(← part h₂ k))
  let t := mkCIdent c
  let guardedId := rootIdent (c ++ `guarded)
  let (refl, trans) ←
    liftTermElabM do
        if n == 1 then
          pure (refls[0]!, transs[0]!)
        else
          return (← `(⟨$refls,*⟩), ← `(⟨$transs,*⟩))
  elabGenerated
      (←
        `(
public instance $guardedId:ident : Millipede.Guarded $t where
rel a b := $rel
refl _ := $refl
trans := fun $h₁ $h₂ => $trans))
  elabGenerated
      (←
        `(
@[grind =]
public theorem $(rootIdent (c ++ `guarded_rel)) (a b : $t) : Millipede.Guarded.rel a b = ($rel) :=
rfl))
  for f in frozen do
    let inst := rootIdent (c ++ f.getId.appendBefore "guardFrozen_")
    elabGenerated
        (←
          `(
public instance $inst:ident : Millipede.Guard.Frozen $t $(quote f.getId.toString) :=
⟨⟩))

/-! ## Programs -/

/-- Check the reactor functions of the program `name` against the guards of its root: `step` writes
no frozen field, and when the root is guarded and `step` publishes `keeps`, publish
`name.StepKeeps`, the relation between the root before and after a step, proved by `step.keeps`.
An effectful step's relation holds from a root that fits its signature and meets its
precondition, which `Runs.rel` reads. -/
def programRelation (name : Name) (root : MTy) (rootTy : Term) (step : FnDecl) :
    CommandElabM Unit := do
  if step.writesFrozen then
    throwError "`{step.name}` writes a frozen field, directly or through a callee, which only \
      `init` and the functions it calls may do"
  match ← liftTermElabM (guardKind root) with
  | .free =>
    return
  | .holds =>
    throwError "the root's type, {root.display}, holds guarded data, so it needs a \
      guard of its own, `mp guard`"
  | _ =>
    pure ()
  unless ← liftTermElabM (publishesKeeps step) do
    return
  let stmtName := name ++ `StepKeeps
  let thmName := name ++ `step_keeps
  for n in [stmtName, thmName] do
    if (← getEnv).contains n then
      throwError "`{n}` is already declared; the names of the program `{name}`'s relation are \
        reserved for `mp`"
  let stepFn := mkCIdent step.name
  -- an effectful step relates the root before and after a step from a root that fits its
  -- signature and meets its precondition, in every run whose callees meet their contracts
  let stmt ←
    if step.effectful then
      `(∀ (ctx : Millipede.Core.Ctx),
            ctx.env.Meets ctx.width $(mkCIdent (step.name ++ `specs)) →
              ∀ (w : Millipede.World) (r : $rootTy),
                Millipede.Guard.Ready $(mkCIdent (step.name ++ `sig))
                    $(mkCIdent (step.name ++ `Pre)) ctx.width r →
                  ∀ (out : Unit × $rootTy × Millipede.World),
                    $stepFn ctx w r = some out → Millipede.Guarded.rel r out.2.1)
    else
      `(∀ (r : $rootTy) (r' : Unit × $rootTy), $stepFn r = some r' → Millipede.Guarded.rel r r'.2)
  let keeps := mkCIdent (step.name ++ `keeps)
  let proof ←
    if step.effectful then
      `(fun ctx meets w r ready => $keeps ctx meets w r ready.1 ready.2)
    else
      pure keeps
  elabGenerated
      (←
        `(
public def $(rootIdent stmtName) : Prop :=
$stmt))
      [stmtName]
  checkGenerated stmtName #[] stmt (← `(Prop))
  elabGenerated
      (←
        `(
public theorem $(rootIdent thmName) : $(mkCIdent stmtName) :=
$proof))
      [thmName]

end Millipede.Meta
