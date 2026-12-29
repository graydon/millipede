module

public import Millipede.Meta.LoopInvariant
public import Millipede.Meta.Proofs
public import Millipede.Meta.Registry
public meta import Millipede.Meta.Proofs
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
  precondition at a call, a private callee's name without its private prefix;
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
of an `if` is named after its branch, as `h_find_ok` or `h_then`, and keeps the form `vcgen`
gives it, such as `decide (i < n) = true`. The function's own precondition is `h_pre`. A name that comes again on one path is numbered from its second time on, as `h_find_2`,
so an edit changes a goal's names only when it adds a call of the same callee or a branch of the
same name ahead of them on that path. A goal with a hypothesis `False`, or with a hypothesis and its
negation, is closed.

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
  | (``List.cons, #[_, h, t]) => do
    return (← nameOf? h) :: (← namesOf? t)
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
def Origin.tag (o : Origin) : Name :=
  o.kind ++ o.counter

/-- Give the hypotheses that follow the label `o` in `goal` their names: in `loop_step` the counter
values done, the counter, the values left and the split of the range, then in `loop_step` and
`loop_exit` the parts of the carried state, when as many follow as the loop carries, and the
invariant. -/
def nameHyps (goal : MVarId) (o : Origin) : MetaM MVarId :=
  goal.withContext do
    let after :=
      (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
        d.index > o.decl.index && !d.isImplementationDetail
    let counter := if o.counter.isAnonymous then `cur else o.counter
    let (lead, rest) :=
      if o.kind == `loop_step then ([o.pref, counter, o.suff, `hsplit], after.extract 4 after.size)
      else if o.kind == `loop_exit then ([], after) else ([], #[])
    let mut goal := goal
    for (d, n) in after.toList.zip lead do
      goal ← goal.rename d.fvarId n
    if o.kind != `loop_step && o.kind != `loop_exit then
      return goal
    -- the parts of the state come before the first proposition, which is the invariant
    let props ← rest.mapM fun d => isProp d.type
    let parts := (rest.zip props).toList.takeWhile (!·.2) |>.map (·.1)
    -- a loop that carries no variable carries `()`, which has no name
    let state := parts.filter fun d => !(d.type.isConstOf ``PUnit || d.type.isConstOf ``Unit)
    if state.length == o.state.length then
      for (d, n) in state.zip o.state do
        goal ← goal.rename d.fvarId n
    if let some inv := rest[parts.length]? then
      goal ← goal.rename inv.fvarId `hinv
    return goal

/-- The Millipede function whose contract part `part`, `Pre` or `Post`, the proposition `ty` is. -/
def contractOf? (env : Environment) (part : String) (ty : Expr) : Option Name :=
  match ty.getAppFn with
  | .const c _ =>
    if c.isStr && c.getString! == part && (findFn? env c.getPrefix).isSome then some c.getPrefix
    else none
  | _ => none

/-- Name the hypotheses of `goal` by the source, in the order of the path: a callee's
postcondition `h_find` after the callee `Map.find`, the equation of a `match` arm or the test of
an `if` after its branch, as `h_find_ok` or `h_then`, and the function's own precondition `h_pre`.
A name that comes again on the path is numbered from its second time, as `h_find_2`. -/
def nameSourceHyps (goal : MVarId) (decls : Array LocalDecl) : MetaM MVarId := do
  let env ← getEnv
  let mut goal := goal
  let mut seen : Std.HashMap String Nat := {}
  -- a branch's label directly follows its condition, when the branch has one
  let mut prev : Option LocalDecl := none
  for d in decls do
    let ty ← instantiateMVars d.type
    let cond := prev.filter fun (l : LocalDecl) => l.type.isAppOf ``Eq || l.type.isAppOf ``Not
    let base? :=
      if let some (_, b) := takenOf? d then cond.map (b, ·)
      else
        if let some c := contractOf? env "Post" ty then some (c.getString!, d)
        else
          if (contractOf? env "Pre" ty).isSome && !seen.contains "pre" then some ("pre", d)
          else none
    if let some (base, h) := base? then
      let k := seen.getD base 0 + 1
      seen := seen.insert base k
      let name := Name.mkSimple (if k == 1 then s!"h_{base}" else s!"h_{base}_{k}")
      goal ← goal.rename h.fvarId name
    prev := some d
  return goal

/-- Name the goal `goal` by where it comes from, name the hypotheses of each loop it falls in and
those the source names, and take away the labels and the trivial hypotheses that `vcgen`
leaves. -/
def nameGoal (goal : MVarId) : MetaM MVarId :=
  goal.withContext do
    let env ← getEnv
    let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    let origins := decls.filterMap originOf?
    let target ← instantiateMVars (← goal.getType)
    let failure := (← whnfR target).isAppOf ``Lean.Order.bot || target.isConstOf ``False
    let callee? := contractOf? env "Pre" target
    let place := (origins.back?.map (·.tag)).getD .anonymous
    let kind :=
      if failure then `obligation ++ place
      else
        if let some c := callee? then `pre ++ privateToUserName c
        else if origins.isEmpty then `post else place
    -- the branches taken, in the order the program takes them
    let taken := decls.filterMap takenOf?
    let tag := taken.foldl (fun t (_, n) => t.str n) kind
    let mut goal ← nameSourceHyps goal decls
    -- the hypotheses of an outer loop are named first, so an inner loop's shadow them
    for o in origins do
      goal ← nameHyps goal o
    let mut toClear : Array FVarId := #[]
    for o in origins do
      toClear := toClear.push o.decl.fvarId
    for (d, _) in taken do
      toClear := toClear.push d.fvarId
    for d in decls do
      if (← instantiateMVars d.type).isAppOf ``Lean.Order.top then
        toClear := toClear.push d.fvarId
    unless toClear.isEmpty do
      goal ← goal.tryClearMany toClear
    goal.setTag tag
    return goal

/-- Close `goal` when a hypothesis is `False` or is the negation of another, as the same term, and
say whether it was closed. The test is syntactic, so it costs little on large contexts. -/
def closeContradiction (goal : MVarId) : MetaM Bool :=
  goal.withContext do
    let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    let mut seen : Std.HashMap Expr Expr := {}
    let mut negs : Array (Expr × Expr) := #[]
    for d in decls do
      let ty ← instantiateMVars d.type
      if ty.isConstOf ``False then
        goal.assign (← mkFalseElim (← goal.getType) d.toExpr)
        return true
      seen := seen.insert ty d.toExpr
      if let some p := ty.not? then
        negs := negs.push (p, d.toExpr)
    for (p, hNot) in negs do
      if let some hPos := seen[p]? then
        goal.assign (← mkAbsurd (← goal.getType) hPos hNot)
        return true
    return false

/-- The types of the named constants that the automation reads as their values. -/
def numericTypes : List Name :=
  [``Nat, ``Int, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64]

/-- The operations on two numbers that a named constant's value may apply. -/
def numericOps : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``HAnd.hAnd,
    ``HOr.hOr, ``HXor.hXor, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight]

/-- The modules whose constants a proof names as they are: Lean's and the elaborator's, whose
lemmas are stated of the names, as `Scalar.toNat_lt` is of `sizeMax`. -/
def keepsNames (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    [`Init, `Std, `Lean, `Millipede.Meta, `Millipede.Core].any (·.isPrefixOf m)

/-- The value of `c` when it is a named constant: an `abbrev` of a program's module, of a type of
`numericTypes`, whose value is a numeral or arithmetic of `numericOps` on numerals and other named
constants. A `def`, such as the prime of Poly1305, keeps its name, since lemmas are stated of it
and `rw` matches it only as written, where it sees through an `abbrev`. -/
partial def constValue? (env : Environment) (c : Name) : Option Expr := do
  let some (.defnInfo info) := env.find? c | none
  guard (info.hints matches .abbrev && info.levelParams.isEmpty && !keepsNames env c)
  let .const ty [] := info.type | none
  guard (numericTypes.contains ty)
  guard (isNumeric info.value)
  return info.value
where
  /-- Whether `e` is a numeral, character coercion, or arithmetic on numerals and named constants. -/
  isNumeric (e : Expr) : Bool :=
    match e with
    | .lit (.natVal _) => true
    | .mdata _ e => isNumeric e
    | .const c [] => (constValue? env c).isSome
    | _ =>
      let args := e.getAppArgs
      match e.getAppFn with
      | .const f _ =>
        if f == ``OfNat.ofNat && args.size == 3 then args[1]!.isRawNatLit
        else
          if f == ``Char.ofNat && args.size == 1 then isNumeric args[0]!
          else
            if (f == ``Coe.coe || f == ``CoeT.coe || f == ``CoeHTCT.coe) && args.size == 4 then
              isNumeric args[3]!
            else
              if f == ``Char.toNat && args.size == 1 then isNumeric args[0]!
              else
                if numericOps.contains f && args.size == 6 then
                  isNumeric args[4]! && isNumeric args[5]!
                else if f == ``Neg.neg && args.size == 3 then isNumeric args[2]! else false
      | _ => false

/-- `e` with each named constant replaced by its value, and the constants of the values in turn,
which is `e` up to unfolding definitions. -/
partial def unfoldConsts (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let values := e.getUsedConstants.filterMap fun c => (constValue? env c).map (c, ·)
  if values.isEmpty then
    return e
  unfoldConsts <|
      e.replace fun
        | .const c [] => values.find? (·.1 == c) |>.map (·.2)
        | _ => none

/-- `mp_unfold_consts` reads each named constant of the goal and of its hypotheses as its value,
so that `omega`, which reads a name as an unknown, sees the number. A named constant is an
`abbrev` of a program's module, such as `public abbrev roundCount : Nat := 10`, of a type of
`numericTypes`, whose value is a numeral or arithmetic on numerals and other such constants. The
goal changes only up to unfolding definitions, and the tactic never fails. -/
elab "mp_unfold_consts" : tactic =>
  liftMetaTactic fun goal =>
    goal.withContext do
      let mut goal := goal
      let target ← instantiateMVars (← goal.getType)
      let target' ← unfoldConsts target
      if target' != target then
        goal ← goal.replaceTargetDefEq target'
      for d in ← getLCtx do
        if d.isImplementationDetail || d.isLet || !(← isProp d.type) then
          continue
        let ty ← instantiateMVars d.type
        let ty' ← unfoldConsts ty
        if ty' != ty then
          goal ← goal.replaceLocalDeclDefEq d.fvarId ty'
      return [goal]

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
    for g in ← getUnsolvedGoals do
      unless ← closeContradiction g do
        out := out.push g
  setGoals out.toList

/-- `mp_vcgen [lemmas]` proves the specification of the function that `mp prove` proves by
`vcgen`, with its body, precondition and postcondition unfolded and the extra `lemmas`, and names
each goal left by where it comes from and its hypotheses by the source. The parameters are
introduced under their names. Each goal reads its named constants as numbers, as
`mp_unfold_consts` does. A loop's static bound, which is a fact about numbers, is discharged, and
so is a goal whose hypotheses contradict each other. -/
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
  -- a named constant is read as its number, and a loop's bound is a fact about numbers that the
  -- range's bounds give
  let mut out := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    evalTactic (← `(tactic| mp_unfold_consts))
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

@[tactic mpCase]
def evalMpCase : Tactic := fun stx => do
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
    else
      kept := kept.push g
  unless found do
    let tags ← kept.mapM (·.getTag)
    throwError "no goal is named {names.toList}; the goals are named {tags.toList.eraseDups}"
  setGoals kept.toList

/-- The lemmas that `mp_norm` simplifies verification conditions of `Reader`, `Writer`, `Slice`
and `Range` with. -/
def normSimpLemmas : Array Name :=
  #[``Millipede.Slice.len, ``Millipede.Slice.toVector, ``Millipede.Slice.toList_ofVector,
    ``Millipede.Slice.toList_toVector, ``Vector.length_toList, ``Vector.getElem_mk,
    ``List.getElem_toArray, ``Millipede.Window.pos, ``Millipede.Window.end,
    ``Millipede.Window.start_lo, ``Millipede.Window.start_hi, ``Millipede.Window.rest_start,
    ``Millipede.Window.rest_empty, ``Millipede.Window.rest_whole, ``Millipede.Window.rest_length,
    ``Millipede.Window.rest_length_of_slice, ``Millipede.list_drop_take_drop,
    ``Millipede.list_take_take_sub, ``Millipede.written_zero, ``Millipede.written_set,
    ``Millipede.written_map, ``Millipede.written_put_bytes, ``Millipede.written_append_bytes,
    ``Millipede.length_written, ``List.append_assoc, ``List.nil_append, ``List.append_nil,
    ``Millipede.Scalar.bound, ``Millipede.sizeMax_eq, ``Millipede.Scalar.toNat, ``id_eq,
    ``Nat.zero_add, ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``Bool.not_eq_true',
    ``Bool.not_eq_false, ``UInt8.lt_iff_toNat_lt, ``UInt32.lt_iff_toNat_lt,
    ``UInt64.lt_iff_toNat_lt, ``Nat.not_lt]

/-- Assert `proof` in `goal` under a fresh name based on `base` when no proposition in `goal`'s
context already has a definitionally equal type. -/
def assertIfAbsent (goal : MVarId) (base : Name) (proof : Expr) : MetaM MVarId :=
  goal.withContext do
    let ty ← inferType proof
    let mut seen := false
    for d in ← getLCtx do
      if d.isImplementationDetail then
        continue
      if (← isProp d.type) && (← isDefEq d.type ty) then
        seen := true
        break
    if seen then
      return goal
    let name ← mkFreshUserName base
    let goal ← goal.assert name ty proof
    let (_, goal) ← goal.intro1P
    return goal

/-- Inject `w.inside` (and `w.start.inside` when `w.start` appears in the goal) for each
`Window` hypothesis, `s.bounded` for each `Slice` hypothesis, and `Range.split_usize` for each
`Range.toList = ...` hypothesis, without duplicating facts already in the context. -/
def injectVcFacts (goal : MVarId) : MetaM MVarId := do
  let mut goal := goal
  let decls ←
    goal.withContext do
        pure ((← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail))
  for d in decls do
    let (ty, target, propTypes) ←
      goal.withContext do
          let ty ← whnfR (← instantiateMVars d.type)
          let target ← instantiateMVars (← goal.getType)
          let mut pts := #[]
          for h in ← getLCtx do
            if !h.isImplementationDetail && (← isProp h.type) then
              pts := pts.push (← instantiateMVars h.type)
          pure (ty, target, pts)
    if ty.isAppOfArity ``Millipede.Window 2 then
      try
        let p ← goal.withContext <| mkAppM ``Millipede.Window.inside #[d.toExpr]
        goal ← assertIfAbsent goal (d.userName.appendAfter "_inside") p
      catch _ =>
        pure ()
      let hasStart ←
        goal.withContext do
            try
              let st ← mkAppM ``Millipede.Window.start #[d.toExpr]
              let occurs := fun (e : Expr) => (e.find? (· == st)).isSome
              return occurs target || propTypes.any occurs
            catch _ =>
              return false
      if hasStart then
        try
          let p ←
            goal.withContext do
                let st ← mkAppM ``Millipede.Window.start #[d.toExpr]
                mkAppM ``Millipede.Window.inside #[st]
          goal ← assertIfAbsent goal (d.userName.appendAfter "_start_inside") p
        catch _ =>
          pure ()
    else if ty.isAppOfArity ``Millipede.Slice 1 then
      try
        let p ← goal.withContext <| mkAppM ``Millipede.Slice.bounded #[d.toExpr]
        goal ← assertIfAbsent goal (d.userName.appendAfter "_bounded") p
      catch _ =>
        pure ()
    else if let some (_, lhs, _) := (← goal.withContext <| instantiateMVars d.type).eq? then
      if lhs.isAppOf ``Millipede.Range.toList then
        try
          let p ← goal.withContext <| mkAppM ``Millipede.Range.split_usize #[d.toExpr]
          goal ← assertIfAbsent goal `hsplit_usize p
        catch _ =>
          pure ()
  return goal

/-- `mp_norm [lemmas]` normalises a verification condition over `Reader`, `Writer`, `Slice` and
`Range`: it injects `w.inside` / `w.start.inside` for `Window` hypotheses, `s.bounded` for
`Slice` hypotheses and `Range.split_usize` for `Range.toList = ...` hypotheses without duplicating
existing facts, simplifies with the standard view and scalar lemmas plus any extra `lemmas`,
rewrites negated `<` comparisons to `≤`, and splits conjunctions and existentials with
`mp_split_hyps`. -/
syntax (name := mpNorm) "mp_norm" (" [" term,* "]")? : tactic

@[tactic mpNorm] def evalMpNorm : Tactic := fun stx => do
  let extra : Array Term := match stx[1].getOptional? with
    | some s => s[1].getSepArgs.map (⟨·⟩)
    | none => #[]
  liftMetaTactic fun g => do return [← injectVcFacts g]
  let base ← normSimpLemmas.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let extraArgs ← extra.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  let args := base ++ extraArgs
  evalTactic (← `(tactic| try simp only [$args,*] at *))
  if (← getUnsolvedGoals).isEmpty then return
  Millipede.Meta.splitHyps

end Millipede.Meta.VcNames
