module

public import Millipede.Meta.LoopInvariant
public meta import Lean

/-!
# The `invariant` clause of a loop

A loop may state its invariant where it is written, as
`for i in lo...<hi invariant pref suff => P do body`, and the clause is a proposition over the
variables in scope at the loop. `pref` and `suff` are the counter values done and left, as in
Lean's own clause. A variable that the loop assigns names, in `P`, its value before the loop,
and its primed name its current value, as a contract names a parameter's value before and after
the call. When the body may `return`, `result` is the value returned, `none` while the loop goes
on. A loop that calls the world names `events`, the events since the loop began, as a contract
names those of a call, and its invariant states that the world is the loop's first world followed
by them, so the code after the loop knows the world it gives back.

The checker records each clause with `register` and gives the loop a name that carries the
clause's number, which reaches the normal form as the name of the loop body's counter binder.
`annotate` then rewrites each such `Loop.run` of the partially evaluated normal form into
`Loop.runWith`, with the clause elaborated in the scope of the loop: the function's parameters and
the variables the body binds before the loop, by their names, while the binders the normal form
adds for its own values are hidden, so they cannot capture a name the clause uses.
-/

@[expose] public meta section

namespace Millipede.Meta.LoopClause

open Lean Meta Elab Term

/-- A reader or writer window in scope at a loop, as its `invariant` clause sees it. This is
data. -/
structure WindowView where
  /-- the window variable's name -/
  name : Name
  /-- whether it is a read-only `Reader` -/
  isReader : Bool
  /-- the root variable holding its underlying data -/
  dataRoot : Name
  /-- the structure field path from `dataRoot` to the slice or array -/
  fields : List Name

/-- The `invariant` clauses of the function being checked, each with the name its goals carry and
the windows in scope, in the order the checker met them. A clause's number is its position. -/
initialize clausesExt : EnvExtension (Array (Syntax × Name × Array WindowView)) ←
  registerEnvExtension (pure #[])

/-- What a loop's name carries after the name the normal form gives its counter, followed by the
number of its clause. -/
def marker : String :=
  "__mp_invariant"

/-- Record the clause `clause` of a loop whose goals are named after `tag`, with the windows
`windows` in scope, and return the name that the loop's counter `counter` takes in the normal
form, which carries the clause's number. -/
def register (clause : Syntax) (tag counter : Name) (windows : Array WindowView := #[]) :
    CoreM Name := do
  let k := (clausesExt.getState (← getEnv)).size
  modifyEnv (clausesExt.modifyState · (·.push (clause, tag, windows)))
  return .mkSimple s!"{counter}{marker}{k}"

/-- The counter's name and the clause's number that a loop's name `s` carries, if it carries one. -/
def unmark? (s : String) : Option (String × Nat) :=
  match s.splitOn marker with
  | [base, k] => k.toNat?.map (base, ·)
  | _ => none

/-- Whether the loop named `name` has an `invariant` clause, so that `vcgen` meets no hole for its
invariant. -/
def hasClause (name : Name) : Bool :=
  (unmark? name.toString).isSome

/-- `Typed.named n x`, which the denotation wraps around a variable's value or a loop's body to
give it the name `n`, taken apart. -/
def named? (e : Expr) : Option (String × Expr) :=
  match e.getAppFnArgs with
  | (`Millipede.Typed.named, #[_, .lit (.strVal n), x]) => some (n, x)
  | _ => none

/-- Whether `e` is the state `st` or a projection of one. -/
partial def isProjOf (st e : Expr) : Bool :=
  e == st ||
    match e with
    | .proj _ _ b => isProjOf st b
    | .app (.app (.app (.const n _) _) _) b => (n == ``Prod.fst || n == ``Prod.snd) && isProjOf st b
    | _ => false

/-- The carried variables of the body `b` of a loop `fun i st => b`, with `st` instantiated, each
with its value as a projection of `st`: the body starts with `let y := named "y" (proj st)` for
each of them, in order. -/
def carried (st b : Expr) : Array (Name × Expr) :=
  Id.run do
    let mut b := b
    let mut out := #[]
    repeat
      let .letE _ _ v rest _ := b | break
      let some (n, proj) := named? v | break
      unless isProjOf st proj do
        break
      out := out.push (.mkSimple n, proj)
      b := rest.instantiate1 proj
    return out

/-- The views of the readers and writers in scope, as a contract reads them: for a reader `r`,
`r.bytes` and `r'.bytes` are `Window.rest r_data r` and `Window.rest r_data r'`; for a writer `w`,
`w.bytes` and `w'.bytes` are the elements before its position at element type, and `w.written` and
`w'.written` read bytes and words as natural numbers. -/
def writerViews (windows : Array WindowView) : MetaM (Array (Name × Expr)) := do
  let lctx ← getLCtx
  let mut out := #[]
  for d in lctx do
    if d.isImplementationDetail || d.userName.hasMacroScopes then
      continue
    unless (← whnfR (← instantiateMVars d.type)).isAppOf `Millipede.Window do
      continue
    let s := d.userName.toString
    let (base, prime) := if s.endsWith "'" then ((s.dropEnd 1).toString, "'") else (s, "")
    let winName := Name.mkSimple s
    let info? := windows.find? (·.name == Name.mkSimple base)
    let (isReader, dataRoot, fields) :=
      match info? with
      | some info => (info.isReader, info.dataRoot, info.fields)
      | none => (false, .mkSimple s!"{base}_data", [])
    let root? :=
      if isReader then lctx.findFromUserName? dataRoot
      else
        lctx.findFromUserName? (.mkSimple s!"{dataRoot}{prime}") <|>
          if prime == "'" then lctx.findFromUserName? dataRoot else none
    let some root := root? | continue
    let dataExpr ←
      try
        fields.foldlM (fun e f => Lean.Meta.mkProjection e f) root.toExpr
      catch _ =>
        continue
    let dataTy ← whnfR (← inferType dataExpr)
    let (rawElems, elemTy) ←
      if dataTy.isAppOf `Millipede.Slice then
        pure (← mkAppM `Millipede.Slice.toList #[dataExpr], dataTy.appArg!)
      else if dataTy.isAppOf ``Vector then
        pure (← mkAppM ``Vector.toList #[dataExpr], dataTy.appFn!.appArg!)
      else
        continue
    if isReader then
      if dataTy.isAppOf `Millipede.Slice then
        let bytes ← mkAppM `Millipede.Window.rest #[dataExpr, d.toExpr]
        out := out.push (Name.str winName "bytes", bytes)
      continue
    let lo ← mkAppM `Millipede.Window.lo #[d.toExpr]
    let bytes ← mkAppM `Millipede.written #[rawElems, lo]
    out := out.push (Name.str winName "bytes", bytes)
    -- any element but a byte or a word reads as itself, as a contract reads it
    let natElems ←
      if elemTy.isConstOf ``UInt8 then
        mkAppM ``List.map #[Lean.mkConst ``UInt8.toNat, rawElems]
      else if elemTy.isConstOf ``UInt64 then
        mkAppM ``List.map #[Lean.mkConst ``UInt64.toNat, rawElems]
      else
        pure rawElems
    let written ← mkAppM `Millipede.written #[natElems, lo]
    out := out.push (Name.str winName "written", written)
  return out

/-- The conjuncts of the proposition `p`. -/
partial def conjuncts (p : Expr) : List Expr :=
  match p.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b
  | _ => [p]

/-- The conjunction of `ps`, `True` when there are none. -/
def conjoin (ps : List Expr) : Expr :=
  match ps.getLast? with
  | none => Lean.mkConst ``True
  | some last => ps.dropLast.foldr mkAnd last

/-- The names of an `invariant` clause's binders and its proposition. -/
def destruct (clause : Syntax) : TermElabM (Name × Name × Syntax) := do
  let fn := clause[1]
  let binders := fn[0].getArgs
  unless binders.size == 2 do
    throwErrorAt clause "the `invariant` clause of a loop binds two names, the counter values done \
      and those left, as in `invariant pref suff => P`"
  let name (b : Syntax) (hole : Name) : TermElabM Name :=
    match b with
    | `($x:ident) => pure x.getId
    | `(_) => mkFreshUserName hole
    | _ => throwErrorAt b "a binder of the `invariant` clause is a name or `_`"
  unless fn[1].isNone do
    throwErrorAt fn[1] "the `invariant` clause takes no type ascription"
  return (← name binders[0]! `pref, ← name binders[1]! `suff, fn[3])

/-- The invariant of a loop over counter values of type `α`, which may return a value of type `ρ`
and carries a state of type `β`, whose body is `body`: the clause `clause` elaborated where the
loop stands, as a function of the counter values done, those left and the pair of the value
returned and the carried state. The `Loop.Names` of the loop come with it. -/
def elabInvariant (clause : Syntax) (tag : Name) (windows : Array WindowView)
    (α ρ β init body : Expr) : TermElabM (Expr × Expr) := do
  let (prefName, suffName, prop) ← destruct clause
  let .lam _ _ (.lam stName stTy b _) _ := body
    | throwErrorAt clause "the body of a loop with an `invariant` clause has no state"
  let returns := !(← whnfR ρ).isConstOf ``Empty
  let listTy := mkApp (.const ``List [.zero]) α
  let stateTy ← mkAppM ``Prod #[← mkAppM ``Option #[ρ], β]
  -- a loop that calls the world carries it first, and its clause names the events since the
  -- loop began `events`
  let world := Lean.mkConst `Millipede.World
  let carriesWorld ←
    do
      let β ← whnfR β
      if β.isAppOfArity ``Prod 2 then
        isDefEq β.appFn!.appArg! world
      else
        pure false
  withLocalDeclD prefName listTy fun pref =>
      withLocalDeclD suffName listTy fun suff => do
        withLocalDeclD (← mkFreshUserName `s) stateTy fun s => do
            withLocalDeclD `events (mkApp (.const ``List [.zero]) (Lean.mkConst `Millipede.Event))
                fun events => do
                withLocalDeclD (← mkFreshUserName stName) stTy fun st => do
                    -- each carried variable's primed name is its projection of the current state
                    let vars := carried st (b.instantiate1 st)
                    let current ← mkAppM ``Prod.snd #[s]
                    let decls ←
                      vars.mapM fun (n, proj) => do
                          let v := proj.replaceFVar st current
                          return (n.appendAfter "'", v)
                    let result ← mkAppM ``Prod.fst #[s]
                    let decls := if returns then decls.push (`result, result) else decls
                    let inv ←
                      withLetDecls decls fun lets => do
                          let views ← writerViews windows
                          withLetDecls views fun viewLets => do
                              let p ← elabTermEnsuringType prop (mkSort .zero)
                              synthesizeSyntheticMVarsNoPostponing
                              let p ← instantiateMVars p
                              if p.hasSyntheticSorry || p.hasMVar then
                                throwErrorAt prop "the invariant does not elaborate"
                              -- the lets are read by their values, which `vcgen` takes apart
                              return (p.replaceFVars viewLets (views.map (·.2))).replaceFVars lets
                                  (decls.map (·.2))
                    -- a loop that has not finished has not returned, which every iteration may rely on
                    let inv ←
                      if returns then
                        mkAppM ``And
                            #[←
                                mkArrow (← mkAppM ``Ne #[suff, ← mkAppOptM ``List.nil #[α]])
                                    (← mkEq result (← mkAppOptM ``Option.none #[ρ])),
                              inv]
                      else
                        pure inv
                    -- the world is the loop's first world followed by the events since, and the conjuncts that
                    -- name them come after the others, so a proof that needs no events drops them all at once
                    let inv ←
                      if carriesWorld then
                        do
                          let parts := conjuncts inv
                          let (named, rest) := parts.partition (·.containsFVar events.fvarId!)
                          let now ← mkAppM ``Prod.fst #[current]
                          let first ←
                            mkAppM ``HAppend.hAppend #[← mkAppM ``Prod.fst #[init], events]
                          let ofEvents ← mkAppM ``And #[← mkEq now first, conjoin named]
                          mkAppM ``And
                              #[conjoin rest,
                                ← mkAppM ``Exists #[← mkLambdaFVars #[events] ofEvents]]
                      else if inv.containsFVar events.fvarId! then
                        throwErrorAt prop "only a loop that calls the world names its `events`"
                      else
                        pure inv
                    let names :=
                      mkAppN (Lean.mkConst ``Millipede.Loop.Names.mk)
                        #[toExpr (str prefName), toExpr (str suffName), toExpr (str tag),
                          toExpr ("result" :: (vars.map (str <| ·.1.appendAfter "'")).toList)]
                    return (← mkLambdaFVars #[pref, suff, s] inv, names)
where
  /-- The name `n` as the string that `Loop.Names` holds, empty for no name. -/
  str (n : Name) : String :=
    if n.isAnonymous then "" else n.eraseMacroScopes.toString (escape := false)
  /-- Bind each name of `decls` to its value with a `let`, in order. -/
  withLetDecls {γ : Type} (decls : Array (Name × Expr)) (k : Array Expr → TermElabM γ) :
    TermElabM γ := go decls.toList #[] k
  go {γ : Type} : List (Name × Expr) → Array Expr → (Array Expr → TermElabM γ) → TermElabM γ
    | [], acc, k => k acc
    | (n, v) :: rest, acc, k => do
      withLetDecl n (← inferType v) v fun x => go rest (acc.push x) k

/-- Whether `e` holds a loop whose name carries a clause. -/
def hasMarked (e : Expr) : Bool :=
  (e.find? fun e =>
      match named? e with
      | some (n, .lam ..) => (unmark? n).isSome
      | _ => false).isSome

/-- `e` with each loop whose name carries a clause rewritten into `Loop.runWith`, its name restored
and its invariant elaborated in the scope of the binders around it. A binder that names a
variable of the program, a `let` of `Typed.named` or the counter of a loop, is in scope under its
name; any other binder is hidden. -/
partial def visit (clauses : Array (Syntax × Name × Array WindowView)) (e : Expr) :
    TermElabM Expr := do
  unless hasMarked e do
    return e
  match e with
  | .lam n t b bi =>
    withLocalDecl (← mkFreshUserName n) bi t fun x => do
        return .lam n t ((← visit clauses (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nondep =>
    let v' ← visit clauses v
    let name ←
      match named? v with
      | some (s, _) =>
        pure (Name.mkSimple s)
      | none =>
        mkFreshUserName n
    withLetDecl name t v fun x => do
        return .letE n t v' ((← visit clauses (b.instantiate1 x)).abstract #[x]) nondep
  | .mdata d b =>
    return .mdata d (← visit clauses b)
  | .proj s i b =>
    return .proj s i (← visit clauses b)
  | .app .. =>
    if let some (s, .lam n t b bi) := named? e then
      -- a named binder, such as a loop's counter, is in scope under its name
      let s := ((unmark? s).map (·.1)).getD s
      let body ←
        withLocalDecl (.mkSimple s) bi t fun x => do
            return .lam n t ((← visit clauses (b.instantiate1 x)).abstract #[x]) bi
      return mkApp3 e.appFn!.appFn!.appFn! e.appFn!.appFn!.appArg! (mkStrLit s) body
    match e.getAppFnArgs with
    | (``Millipede.Loop.run, #[α, ρ, β, inst, range, limit, init, body]) =>
      let some (s, .lam ..) := named? body | return ← visitApp e
      let some (_, k) := unmark? s | return ← visitApp e
      let some (clause, tag, windows) := clauses[k]?
        | throwError "a loop's clause {k} is not recorded"
      let body' ← visit clauses body
      let some (_, lam) := named? body' | throwError "a loop body lost its name"
      let init' ← visit clauses init
      let (inv, names) ← withRef clause (elabInvariant clause tag windows α ρ β init' lam)
      return mkAppN (mkConst ``Millipede.Loop.runWith)
          #[α, ρ, β, inst, ← visit clauses range, limit, init', body', names, inv]
    | _ =>
      visitApp e
  | _ =>
    return e
where
  /-- An application with each part visited. -/
  visitApp (e : Expr) : TermElabM Expr :=
    e.withApp fun f args => do
      return mkAppN (← visit clauses f) (← args.mapM (visit clauses))

/-- The partially evaluated normal form `e`, over the parameters `params` named `names`, with each
loop that has an `invariant` clause rewritten into `Loop.runWith`. The clauses recorded for the
function are taken, so the next function starts with none. -/
def annotate (params : Array Expr) (names : List Name) (e : Expr) : TermElabM Expr := do
  let clauses := clausesExt.getState (← getEnv)
  modifyEnv (clausesExt.setState · #[])
  if clauses.isEmpty then
    return e
  -- the parameters are in scope under their names in the program
  let lctx :=
    (params.zip names.toArray).foldl (init := ← getLCtx) fun lctx (x, n) =>
      lctx.setUserName x.fvarId! n
  withLCtx lctx (← getLocalInstances) (visit clauses e)

end Millipede.Meta.LoopClause
