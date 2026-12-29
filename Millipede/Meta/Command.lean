module

public import Millipede.Meta.Keeps
public import Millipede.Meta.Atomic
public import Millipede.Meta.Events
public import Millipede.Meta.VcNames
public import Millipede.Meta.Linear
public import Millipede.Meta.Foreign
public meta import Millipede.Meta.Keeps
public meta import Millipede.Meta.Atomic
public meta import Millipede.Meta.Events
public meta import Millipede.Meta.VcNames
public meta import Millipede.Meta.Linear
public meta import Millipede.Meta.Foreign
public meta import Millipede.Compile.InlineShape
-- The theorems that the proofs `Meta.Translate` writes cite, imported here rather than there so
-- that they build beside the elaborator.
public import Millipede.Translate.Sound

/-!
# The `mp def` and `mp prove` commands

`mp def f (params) requires P ensures Q : T := body` checks the body, builds its Core term and its
normal form, and generates the following declarations, in which a word or byte of a contract reads
as the natural number it stands for:

- `f`, the normal form, a Lean function into `Option T` that is `none` when an obligation fails;
- `f.core`, the Core term, a `Core.Fn`, private to the module;
- `f.Pre` and `f.Post`, the precondition and postcondition;
- `f.SafeGoal`, the statement that `f` meets every obligation when `f.Pre` holds, and
  `f.Contract`, the statement that its result meets `f.Post`;
- `f.spec`, the Hoare triple that implies both, tagged `@[spec]` so that `vcgen` uses it at calls;
- `f.pre_of_isSome`, which says that `f.Pre` held where `f` gives a result, because the normal form
  of a function with a `requires` clause tests it first;
- `f.atomic`, for a function marked `atomic`, which says that an `err` leaves each exclusive
  parameter as it was, and which `f.Post` holds too.

`mp def` tries to prove `f.spec` with `vcgen` and `grind`. When it succeeds it also proves
`f.safe : f.SafeGoal` and `f.contract : f.Contract`, and when it fails it reports the goals left,
which `mp prove f by tac` proves. `f.safe` also follows from a triple that says only that the
normal form gives a result, which `vcgen` often proves when `f.spec` needs a loop invariant. Both
hold for every environment that meets the callees' specs: the postcondition of `g.coreSpec` says
that a call of a callee `g` gives the normal form's result, and `g.pre_of_isSome` that the call met
`g`'s precondition, which gives `f.denote_eq` the agreement of `g` that it takes. An unproved
`f.safe` is an error once `f.spec` is proved.

A module that imports `f`'s module sees `f`'s declaration and contract and nothing of its body.
The values of `f.sig`, `f.Pre`, `f.Post`, `f.cost`, `f.coreSpec` and `f.Agrees` are public,
because they state what a caller may rely on. The normal form `f` and the statements about it are
public by name and type only, and every theorem is public by its statement only, so a caller's
proof cites `f.spec` and never unfolds `f`. The normal form is noncomputable, so no module runs
it, and the Core term is private, so no importer names it. A function marked `inline` publishes
its body in its module's interface, which the compile of a caller reads.

A function is public or private as Lean decides for a declaration (`isPublicDecl`). A private
function's name is private to its module, and so is every name `mp def` derives from it, so an
importer sees none of them; its records and its declaration in the unit's interface are kept from
the module's public part too. A public function's contract and type therefore name no private
function, and a public `inline` function calls none, which `mp def` refuses.

Within its own module too, a function is seen through its declaration alone once `mp def` has
made its proofs. The body of `f` is held by a private definition with a hidden name, of which `f`
and `f.core` are aliases, and `mp def` ends by making all four irreducible, so `unfold f`,
`simp [f]`, `rfl` and `decide` reach no body. Only the proofs of `f`'s own theorems, made by
`mp def` or `mp prove f`, see it, and `checkSealed` refuses a proof that unfolds another
function's body by any route. The public part of the module holds no body, so an edit of a body
that keeps the declaration leaves it byte for byte as it was and Lake rebuilds no importer.

The statements are built in `Millipede.Meta.Statements`, the proofs in `Millipede.Meta.Proofs`,
the check of what a proof unfolds in `Millipede.Meta.Sealed` and the check of an atomic function
in `Millipede.Meta.Atomic`; this file holds the commands.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- The `requires` clause of a function, its precondition. -/
syntax mpRequires := " requires " term

/-- The `ensures` clause of a function, its postcondition; `result` names the result. -/
syntax mpEnsures := " ensures " term

/-- The `cost` clause of a function, a declared bound on the instructions of one call. -/
syntax mpCost := " cost " term

/-- The `inline` mark of a function, whose module's interface then publishes its body. -/
syntax mpInline := &"inline "

/-- The `atomic` mark of a function, which leaves its exclusive parameters as they were when it
returns `err`. -/
syntax mpAtomic := &"atomic "

/-- `mp def f (params) effects [c] requires P ensures Q cost N : T := body` defines a Millipede
function, `mp def inline f …` one whose body its module's interface publishes, and
`mp def atomic f …` one that leaves its exclusive parameters as they were when it returns `err`. -/
syntax (name := mpDef) (Parser.Command.visibility)? "mp " "def " (mpInline)? (mpAtomic)? ident
  (ppSpace bracketedBinder)* (mpEffects)? (mpEvents)? (mpRequires)? (mpEnsures)? (mpCost)? " : "
  term " := " term : command

/-- `mp prove f by tac` proves the specification `f.spec` of a Millipede function. -/
syntax (name := mpProve) "mp " "prove " ident " by " tacticSeq : command

/-- The parts of an `mp def` command, read from its syntax. This is data. -/
structure MpDefView where
  /-- whether the function is public, exported by its module, as Lean's
  `Visibility.isInferredPublic` reads the command's visibility and the scope -/
  isPublic : Bool
  /-- whether the function is marked `inline` -/
  inline : Bool
  /-- whether the function is marked `atomic` -/
  atomic : Bool
  /-- the function's name as written -/
  id : Ident
  /-- the parameters -/
  binders : Array Syntax
  /-- the classes of the `effects` clause, when there is one -/
  effects? : Option (List Name)
  /-- the `events` clause, when there is one -/
  events? : Option (TSyntax ``mpEvents)
  /-- the precondition of the `requires` clause -/
  requires? : Option Term
  /-- the postcondition of the `ensures` clause -/
  ensures? : Option Term
  /-- the bound of the `cost` clause -/
  cost? : Option Term
  /-- the result type -/
  result : Term
  /-- the body -/
  body : Term

/-- Refuse the public function `id` when `e`, its `part`, names a private Millipede function or a
name `mp def` made for one, such as `g.Post`, because the module's public part holds `e`, and the
function is kept from it. Other private constants, such as the auxiliary proofs Lean makes, are
left to Lean. -/
def refusePrivateMention (id : Ident) (part : String) (e : Expr) : TermElabM Unit := do
  let env ← getEnv
  let privateFn? (c : Name) : Option Name :=
    if !isPrivateName c then none
    else
      if (findFn? env c).isSome then some c
      else if (findFn? env c.getPrefix).isSome then some c.getPrefix else none
  if let some g := (← instantiateMVars e).getUsedConstants.findSome? privateFn? then
    throwErrorAt id "`{id.getId}` is public, but its {part} names `{privateToUserName g}`, which \
      is private to this module; make `{id.getId}` private, or `{privateToUserName g}` public"

/-- Whether the function `id`, declared with the visibility `vis?`, is public, exported by its
module: `public` or `private` as written, and private when written without either, as Lean's
`Visibility.isInferredPublic` decides outside a `public section`. Such an `mp def` inside a
`public section` is refused, because a section would make every function in it public, and a
module exports only the functions it marks `public` one by one. -/
def isPublicDecl (vis? : Option (TSyntax ``Parser.Command.visibility)) (id : Ident) :
    CommandElabM Bool := do
  match vis? with
  | some v =>
    match v with
    | `(Parser.Command.visibility| private) =>
      return false
    | `(Parser.Command.visibility| public) =>
      return true
    | _ =>
      throwErrorAt v "unexpected visibility modifier"
  | none =>
    if (← getScope).isPublic then
      throwErrorAt id "`{id.getId}` is inside a `public section`, which would export every \
        function in it; write `public mp def {id.getId}` for a function of the module's \
        interface, and declare the others outside the section, where they are private"
    return false

/-- The full name of the function `id` declared with `view`'s visibility: under the current
namespace, and made private to the module, as Lean makes the name of a private declaration, when
the function is not public. Every name `mp def` derives from it, `f.Pre`, `f.spec` and the rest,
is then private too, so no importer names any of them. -/
def MpDefView.declName (view : MpDefView) : CommandElabM Name := do
  let name := (← getCurrNamespace) ++ view.id.getId
  let env ← getEnv
  return if view.isPublic then name else mkPrivateName env name

/-- Read an `mp def` command. -/
def MpDefView.read (stx : Syntax) : CommandElabM MpDefView := do
  let
    `(
$[$vis?:visibility]?mp def $[$inl:mpInline]?$[$atomic:mpAtomic]?$id:ident
$binders*$[$eff:mpEffects]?$[$events?:mpEvents]?$[$pre:mpRequires]?$[$post:mpEnsures]?$[$bound:mpCost]? :
$result := $body) :=
    stx
    | throwUnsupportedSyntax
  let isPublic ← isPublicDecl vis? id
  let requires? ←
    pre.mapM fun
        | `(mpRequires| requires $p) => pure p
        | _ => throwUnsupportedSyntax
  let ensures? ←
    post.mapM fun
        | `(mpEnsures| ensures $q) => pure q
        | _ => throwUnsupportedSyntax
  let cost? ←
    bound.mapM fun
        | `(mpCost| cost $n) => pure n
        | _ => throwUnsupportedSyntax
  return { isPublic, inline := inl.isSome, atomic := atomic.isSome, id,
           binders := binders.map (·.raw), effects? := declaredEffects eff, events?, requires?,
           ensures?, cost?, result, body }

/-- Refuse the command `cmd` in a file that is not a module or that imports a module with
`import all`, because such a file sees the bodies of the functions it imports, and while a syntax
extension that `mp` does not admit is in force (`refuseForeignSyntax`). A file that only links,
with `mp emit` and `mp build`, may be either, since it defines and proves nothing. -/
def requireModule (ref : Syntax) (cmd : String) : CommandElabM Unit := do
  let header := (← getEnv).header
  let link := "a file that only links, with `mp emit` and `mp build`, may be one"
  unless header.isModule do
    throwErrorAt ref "`{cmd}` is refused in a file that is not a module, which sees the bodies \
      of the functions it imports; {link}"
  if let some i := header.imports.find? (·.importAll) then
    throwErrorAt ref "`{cmd}` is refused in a module that imports `{i.module}` with the `all` \
      modifier, which sees the bodies of its functions; {link}"
  refuseForeignSyntax ref cmd
  if cmd != "mp def" && cmd != "mp prove" then
    commitPendingAll

/-- Run the command `x` so that it records nothing when it fails: the environment is restored to
what it was before `x`, so a failed `mp` command leaves no record of a function, a contract or a
unit behind. -/
def failClosed (x : CommandElabM Unit) : CommandElabM Unit := do
  let env ← getEnv
  try
    x
  catch ex =>
    setEnv env
    throw ex

/-- Run `x` with the bodies of the function `info` visible, for the proofs of its own theorems:
the constants that hold them are semireducible within a scope that ends with `x`. -/
def withOwnBodies {α : Type} (info : FnDecl) (x : CommandElabM α) : CommandElabM α := do
  pushScope
  let sealedNames ←
    (bodyConsts (← getEnv) info).filterM fun n => return (← getReducibilityStatus n) == .irreducible
  let ids := sealedNames.toArray.map mkCIdent
  try
    unless ids.isEmpty do
      elabGenerated
          (←
            `(
attribute [local semireducible] $ids*))
    x
  finally
    popScope

/-- Make the bodies of the function `info` irreducible, once the proofs of its theorems are
made, so that no later command sees them. Calls `elabAttr` directly so sealing `info`'s own
already-defined bodies does not flush unrelated pending async proofs. -/
def sealBodies (info : FnDecl) : CommandElabM Unit := do
  let ids := (bodyConsts (← getEnv) info).toArray.map mkCIdent
  let cmd ←
    `(
attribute [irreducible] $ids*)
  let before := errorCount (← get).messages
  Lean.Elab.Command.elabAttr cmd
  if errorCount (← get).messages > before then
    throwError "`mp` could not seal the bodies of `{info.name}`, so the command is refused"

/-- The statements of a body: the elements of a `do` block, or a term read as a block of
term-level `let`s ending in an expression. -/
partial def bodyElems (body : Term) : TermElabM (List Syntax) := do
  match body with
  | `(do $seq) =>
    return (doElems seq).toList
  |
  `(let $x:ident : $t := $e;
      $b) =>
    return (← `(doElem| let $x:ident : $t := $e)) :: (← bodyElems b)
  |
  `(let $x:ident := $e;
      $b) =>
    return (← `(doElem| let $x:ident := $e)) :: (← bodyElems b)
  | _ =>
    return [← `(doElem| $body:term)]

/-- The parameters of an `mp def` from its binders, which are explicit and have types. -/
def readParams (binders : Array Syntax) : CheckM (List (Name × MTy)) := do
  let mut out := #[]
  for b in binders do
    let `(bracketedBinder| ($xs* : $ty)) := b
      | throwErrorAt b "a parameter is written `(x : T)`, with a type"
    for x in xs do
      -- a reader or writer parameter is its slice and its window
      if let some ps← readerParams? x.raw.getId ty mtyOfExpr then
        out := out ++ ps.toArray
      else
        out := out.push (x.raw.getId, ← checkType ty)
  return out.toList

/-- Check the body of an `mp def` and build its Core function and its record, with the typed body
and the unique ids of its parameters. -/
def checkMpDef (name : Name) (binders : Array Syntax) (resultStx bodyStx : Term)
    (hasEnsures inline : Bool) : TermElabM (LocalFn × List St × List Nat) := do
  let go : CheckM (LocalFn × List St × List Nat) := do
    let params ← readParams binders
    let result ← checkType resultStx
    if result matches .slice .. then
      throwErrorAt resultStx "a slice is not returned, because it would outlive the array it views"
    let mut ctx : CheckCtx := { vars := [], result, inLoop := false }
    let mut ids := #[]
    for (x, ty) in params do
      let (v, ctx') ← bindVar ctx x ty (ty matches .ref true _ | .slice true _)
      ctx := ctx'
      ids := ids.push v.id
    let body ← checkBlock ctx (← bodyElems bodyStx) result
    checkLinear ((ids.toList.zip params).map fun (id, x, ty) => (id, x, ty)) body
    -- the labels are checked, and `declassify` and `endorse` removed
    let labelled ←
      checkLabels
          { name, binders, resultStx, bodyStx, paramIds := ids.toList, paramTys := params.map (·.2),
            result, body, callees := (blockCallees body).eraseDups }
    let body := labelled.body
    -- the capabilities are checked and erased, and everything after is made without them
    let erased ←
      eraseCaps name ((ids.toList.zip params).map fun (id, x, ty) => (id, x, ty)) result body
    let (params, result, body) := (erased.params.map (·.2), erased.result, erased.body)
    let sig : Sig := { params := params.map (·.2.core), result := result.core }
    let fn : Fn :=
      { name := toString name, sig, body := coreOfBody (erased.params.map (·.1)) body, inline }
    let callees := (blockCallees body).eraseDups
    let info : LocalFn :=
      { name, sym := toString name, params, result, sig, proved := false, body := fn, callees,
        hasEnsures, inline, caps := erased.caps, labels := labelled.sig }
    return (info, body, erased.params.map (·.1))
  go.run' 0

/-- The typed term of a function's body and its normal form. A body that no typed term covers is
refused. `ids` are the unique ids of the parameters. -/
def typedBody (info : LocalFn) (ids : List Nat) (body : List St) :
    TermElabM (Translate.Body × Expr × Expr) := do
  let env ← getEnv
  tryCatchRuntimeEx
      (do
        let pre? := if info.hasRequires then some (info.name ++ `Pre) else none
        let b ←
          Translate.translate
              { name := info.name, params := ids.zip info.params, result := info.result,
                body := body, callees := premisesOf env info, pre? := pre?, fx := info.effectful,
                generic := info.generic }
        let (type, value) ← Translate.normalForm b (info.params.map (·.1))
        trace[mp.translate] "{info.name}: the normal form {value}"
        return (b, type, value))
      fun e =>
      throwError "the body of `{info.name}` is not covered by a typed term, so it has no \
      normal form: {e.toMessageData}"

/-- The names `mp def name` or `mp extern` creates for a function, besides the hidden bodies:
its normal form, Core term, signature, contract, cost, statements and contract theorems. -/
def reservedNames (name : Name) : List Name :=
  [name, name ++ `core, name ++ `sig, name ++ `Pre, name ++ `Post, name ++ `cost, name ++ `CostLe,
    name ++ `coreSpec, name ++ `specs, name ++ `SafeGoal, name ++ `Contract, name ++ `Agrees,
    name ++ `DenoteEq, name ++ `spec, name ++ `safe, name ++ `contract, name ++ `denote_eq,
    name ++ `cost_le, name ++ `pre_of_isSome, name ++ `triple, name ++ `budgets, name ++ `EventsLe,
    name ++ `events_le, name ++ `atomic, name ++ `keeps]

/-- Refuse a command that declares `names` when any of them, or a name that Lean reserves for the
equation lemmas of one of them, is already taken, public or private, because `mp` would then take
that declaration for its own, or fail to make its own. `what` says whose names they are. -/
def refuseTaken (names : List Name) (what : MessageData) : CommandElabM Unit := do
  let env ← getEnv
  for n in names.flatMap fun n => [n, n.str "eq_def", n.str "eq_unfold", n.str "eq_1"] do
    let n := privateToUserName n
    if env.contains n || env.contains (mkPrivateName env n) then
      throwError "`{n}` is already declared; {what} are reserved for `mp`"

/-- Refuse to declare the function `name` when any name it would create is already taken, because
`mp` would then prove theorems against that declaration and record them as the function's
contract. -/
def refuseTakenNames (name : Name) : CommandElabM Unit :=
  refuseTaken (reservedNames name)
    m!"the names of `{name}`'s normal form, Core term, signature, \
    contract, statements and theorems"

/-- `set_option mp.autoProve false` leaves the specification of each `mp def` to the `mp prove`
that follows it, rather than trying the automation first. -/
register_option mp.autoProve : Bool := {
  defValue := true
  descr := "whether `mp def` tries to prove a function's specification by its automation"
}

/-- The conjunction `t ∧ extra`, with `extra` joined at the right end of `t`'s own chain of
conjuncts, so that `a ∧ b` becomes `a ∧ b ∧ extra` and a proof that takes `t` apart by its first
conjuncts still does. -/
partial def appendConjunct (t extra : Term) : MacroM Term := do
  match t with
  | `($a ∧ $b) =>
    `($a ∧ $(← appendConjunct b extra))
  | _ =>
    `($t ∧ $extra)

/-- The precondition `requires?` followed by the bound `x < 2 ^ 32` of each size `x` that a function
takes by value. The proof that a call of the function agrees with its Core meaning needs each size
argument to fit a word, which `2 ^ 32` bounds on every target, so a caller proves the bound with the
rest of the precondition, and the body may assume it. -/
def withSizeBounds (params : List (Name × MTy)) (requires? : Option Term) : MacroM (Option Term) :=
  do
  let bounds ← (params.filter (·.2 == .usize)).mapM fun (x, _) => `($(mkIdent x) < 2 ^ 32)
  bounds.foldlM (init := requires?) fun acc b =>
      match acc with
      | some t => some <$> appendConjunct t b
      | none => pure (some b)

/-- Recursively collect `c` and every new constant in `after` (absent from `before`) that `c`'s
type or value depends on, appending each constant after all of its new dependencies so auxiliary
lemmas and deferred theorems form a single topologically ordered array. -/
partial def collectPendingConst (before after : Environment) (c : Name)
    (acc : NameSet × Array ConstantInfo) : NameSet × Array ConstantInfo :=
  let (seen, order) := acc
  if seen.contains c || before.contains c then (seen, order)
  else
    match after.find? c with
    | none => (seen, order)
    | some ci =>
      let value? : Option Expr :=
        match ci with
        | .defnInfo d => some d.value
        | .thmInfo t => some t.value
        | _ => none
      match value? with
      | none => (seen, order)
      | some val =>
        let acc := (seen.insert c, order)
        let acc :=
          ci.type.getUsedConstants.foldl (fun a n => collectPendingConst before after n a) acc
        let (seen, order) :=
          val.getUsedConstants.foldl (fun a n => collectPendingConst before after n a) acc
        (seen, order.push ci)

/-- Package the deferred constants, auxiliary private lemmas, contract records, and proof status
produced by an async worker into a `PendingProofs` value in unified topological dependency order,
preserving `prev`'s full ordered list before the new entries when `mp prove` extends `mp def`. -/
def buildPendingProofs (asyncOwner : Name) (anchorNames deferredNames : Array Name)
    (envBaseForAux finalEnv : Environment) (prevTask? : Option (Task PendingProofs)) :
    PendingProofs :=
  Id.run do
    let before := envBaseForAux.setExporting false
    let after := finalEnv.setExporting false
    let mut acc : NameSet × Array ConstantInfo :=
      (anchorNames.foldl (·.insert ·) ({} : NameSet), #[])
    for d in deferredNames do
      acc := collectPendingConst before after d acc
    let newConsts := acc.2
    let localContracts := contractExt.getState (asyncMode := .local) finalEnv
    let mut contracts : Array (Name × Name) := #[]
    for n in anchorNames ++ deferredNames do
      if let some owner := localContracts.find? n then
        contracts := contracts.push (n, owner)
    let status? := (proofStatusExt.getState (asyncMode := .local) finalEnv).find? asyncOwner
    return match prevTask? with
      | some pt =>
        let prev := pt.get
        { consts := prev.consts ++ newConsts
          contracts := prev.contracts ++ contracts
          status? := status? <|> prev.status? : PendingProofs }
      | none => { consts := newConsts, contracts, status? : PendingProofs }

/-- Register `anchors` theorem signatures asynchronously on the main environment, run `anchorAct`
and commit `anchors` to the main kernel environment immediately, then await `waitFns` inside the
worker and run `bodyAct` to produce `deferredNames` (`spec`, `safe`, `contract`, `keeps`, `atomic`).
Splitting `anchorAct` from `waitFns` ensures `commitCheckEnv` never imports callee theorems into
the main kernel environment before `commitPendingFor` installs them on the main thread. -/
def runProofsAsync (desc : String) (asyncOwner : Name) (isPublic : Bool)
    (anchors : Array (Name × Expr)) (deferredNames : Array Name) (anchorAct : CommandElabM Unit)
    (waitFns : List Name) (bodyAct : CommandElabM Unit) (stx? : Option Syntax := none)
    (prevTask? : Option (Task PendingProofs) := none) : CommandElabM Unit := do
  if !(Elab.async.get (← getOptions)) then
    anchorAct
    commitPendingFor waitFns
    bodyAct
    return
  let envBefore ← getEnv
  let mut anchorResults : Array (Name × Expr × Environment.AddConstAsyncResult) := #[]
  let exportedKind? := if isPublic then some ConstantKind.axiom else none
  for (thmName, stmtTy) in anchors do
    let res ← (← getEnv).addConstAsync (reportExts := false) thmName .thm exportedKind?
    res.commitSignature { name := thmName, levelParams := [], type := stmtTy }
    setEnv res.mainEnv
    anchorResults := anchorResults.push (thmName, stmtTy, res)
  let provedPromise ← IO.Promise.new (α := PendingProofs)
  modifyEnv (pendingProofsExt.modifyState · (·.insert asyncOwner (provedPromise.resultD {})))
  let cancelTk ← IO.CancelToken.new
  let commitAnchors (aEnv : Environment) : IO Unit := do
    for (thmName, stmtTy, res) in anchorResults do
      if ((aEnv.setExporting false).find? thmName).isSome then
        let exportedInfo? :=
          if isPublic then
            some
              (.axiomInfo { name := thmName, levelParams := [], type := stmtTy, isUnsafe := false })
          else none
        res.commitConst aEnv (exportedInfo? := exportedInfo?)
        res.commitCheckEnv aEnv
  let snapAct ←
    Command.wrapAsyncAsSnapshot (cancelTk? := cancelTk) (desc := desc) fun () => do
        setEnv (currentAsyncOwnerExt.setState (inAsyncProofExt.setState envBefore true) asyncOwner)
        let anchorsCommittedRef ← IO.mkRef false
        let envBaseRef ← IO.mkRef envBefore
        try
          anchorAct
          commitAnchors (← getEnv)
          anchorsCommittedRef.set true
          commitPendingFor waitFns
          envBaseRef.set (← getEnv)
          bodyAct
        finally
          let finalEnv ← getEnv
          unless ← anchorsCommittedRef.get do
            commitAnchors finalEnv
          let pending :=
            buildPendingProofs asyncOwner (anchors.map (·.1)) deferredNames (← envBaseRef.get)
              finalEnv prevTask?
          provedPromise.resolve pending
  let task ← BaseIO.asTask (snapAct ())
  Command.logSnapshotTask { stx? := stx?, task, cancelTk? := cancelTk }

/-- Collect all identifier string components appearing in `stx` and whether `stx` mentions a
tactic (`vcgen`, `mp_vcgen`, `mp_vc`) that reads `@[spec]` globally. -/
partial def scanDeclRefs (stx : Syntax) : Std.HashSet String × Bool :=
  go stx ({}, false)
where go (s : Syntax) (acc : Std.HashSet String × Bool) : Std.HashSet String × Bool :=
    match s with
    | .ident _ _ val _ =>
      let (names, needsAll) := acc
      let rec addParts (n : Name) (set : Std.HashSet String) : Std.HashSet String :=
        match n with
        | .str p part => addParts p (set.insert part)
        | _ => set
      let short :=
        match val with
        | .str _ s => s
        | _ => ""
      let needsAll := needsAll || short == "vcgen" || short == "mp_vcgen" || short == "mp_vc"
      (addParts val names, needsAll)
    | .atom _ val =>
      let (names, needsAll) := acc
      let needsAll := needsAll || val == "vcgen" || val == "mp_vcgen" || val == "mp_vc"
      (names, needsAll)
    | .node _ _ args => args.foldl (fun a child => go child a) acc
    | .missing => acc

/-- Flush only the pending async proofs that a Lean declaration `stx` may reference (or all of
them when `stx` invokes `vcgen` / `mp_vcgen` / `mp_vc`). -/
def commitPendingForDecl (stx : Syntax) : CommandElabM Unit := do
  let pending := (pendingProofsExt.getState (← getEnv)).toList.map (·.1)
  if pending.isEmpty then
    return
  let (refs, needsAll) := scanDeclRefs stx
  if needsAll then
    commitPendingFor pending
    return
  let needed :=
    pending.filter fun fn =>
      match privateToUserName fn with
      | .str _ s => refs.contains s
      | _ => true
  unless needed.isEmpty do
    commitPendingFor needed

/-- Flush all pending async proofs before `#check` so checks of `f.spec` / `f.safe` see the exact
proved or unproved state. -/
@[command_elab Lean.Parser.Command.check]
def elabMpCheck : CommandElab := fun stx => do
  commitPendingAll
  Lean.Elab.Command.elabCheck stx

/-- Flush all pending async proofs before `#print` and `#print axioms` so inspections of
`f.spec` / `f.safe` / `f.keeps` see the committed constants. -/
@[command_elab Lean.Parser.Command.print]
def elabMpPrint : CommandElab := fun stx => do
  commitPendingAll
  Lean.Elab.Command.elabPrint stx

@[command_elab Lean.Parser.Command.printAxioms]
def elabMpPrintAxioms : CommandElab := fun stx => do
  commitPendingAll
  Lean.Elab.Command.elabPrintAxioms stx

/-- Collect target identifier prefixes in an `attribute` command (e.g. `f` from `f.spec` or
`M.f.spec`), plus whether any bare theorem suffix (`spec`, `safe`, etc.) appears (e.g. under
`open f`). Scoping to target prefixes avoids flushing unrelated `mp def`s during `deriving Data`'s
`attribute [grind! .] T.field` check. -/
partial def scanAttrTargets (stx : Syntax) : Std.HashSet String × Bool :=
  go stx ({}, false)
where
  addParts (n : Name) (set : Std.HashSet String) : Std.HashSet String :=
    match n with
    | .str p part => addParts p (set.insert part)
    | _ => set
  isPendingSuffix (s : String) : Bool :=
    s == "spec" || s == "safe" || s == "contract" || s == "keeps" || s == "atomic" ||
      s == "denote_eq" ||
      s == "cost_le" ||
      s == "events_le" ||
      s == "pre_of_isSome"
  go (s : Syntax) (acc : Std.HashSet String × Bool) : Std.HashSet String × Bool :=
    match s with
    | .ident _ _ val _ =>
      let (names, needsAll) := acc
      match val with
      | .str .anonymous leaf => (names, needsAll || isPendingSuffix leaf)
      | .str p _ => (addParts p names, needsAll)
      | _ => acc
    | .node _ _ args => args.foldl (fun a child => go child a) acc
    | _ => acc

/-- Flush pending async proofs referenced by an `attribute` command on the main thread so commands
like `attribute [simp] f.spec` see pending theorems without disturbing unrelated `deriving Data`
attribute checks. -/
@[command_elab Lean.Parser.Command.attribute]
def elabMpAttr : CommandElab := fun stx => do
  if !inAsyncProofExt.getState (← getEnv) then
    let pending := (pendingProofsExt.getState (← getEnv)).toList.map (·.1)
    unless pending.isEmpty do
      let (prefixes, needsAll) := scanAttrTargets stx
      if needsAll then
        commitPendingFor pending
      else
        let needed :=
          pending.filter fun fn =>
            match privateToUserName fn with
            | .str _ s => prefixes.contains s
            | _ => true
        unless needed.isEmpty do
          commitPendingFor needed
  Lean.Elab.Command.elabAttr stx

/-- Flush only pending async proofs referenced by a Lean declaration (`theorem`, `def`, `example`). -/
@[command_elab Lean.Parser.Command.declaration]
def elabMpDeclaration : CommandElab := fun stx => do
  commitPendingForDecl stx
  Lean.Elab.Command.elabDeclaration stx

/-- Flush all pending async proofs at end of file so `attribute [spec]` and proved constants are
committed on the main environment before `.olean` serialization. -/
@[command_elab Lean.Parser.Command.eoi]
def elabMpEoi : CommandElab := fun stx => do
  commitPendingAll
  Lean.Elab.Command.elabEoi stx

/-- Elaborate and record the Core term, `sig`, `Pre`, and `Post` declarations of an `mp def`. -/
def elabMpDefContracts (view : MpDefView) (info : LocalFn) (requires? ensures? : Option Term) :
    CommandElabM Unit :=
  runTerm (!info.generic.isEmpty) <|
    withSealedBodies do
      let name := info.name
      let core := coreName (← getEnv) name
      addMpDef (hiddenName (← getEnv) core) (mkConst ``Core.Fn) (toExpr info.body) (compile :=
          false)
      addMpDef core (mkConst ``Core.Fn) (mkConst (hiddenName (← getEnv) core)) (compile := false)
      addMpDef (name ++ `sig) (mkConst ``Core.Sig) (toExpr info.sig) (expose := true)
      -- a named constant of the contract is stated as its number, so that a proof that unfolds
      -- the contract, by `vcgen` or by hand, reads the number with `omega` and `grind`
      let pre ← VcNames.unfoldConsts (← generalizeVars (← elabContract info.params requires?))
      if view.isPublic then
        refusePrivateMention view.id "precondition" pre
      addMpDef (name ++ `Pre) (← inferType pre) pre (expose := true)
      let primed := info.finals.map fun (x, t) => (x.appendAfter "'", t)
      -- an effectful function's postcondition may name `trace`, `events` and `width` too
      let extra ←
        if info.effectful && info.hasNormalForm then
          traceNames
        else
          pure []
      let post ←
        VcNames.unfoldConsts
            (←
              generalizeVars
                  (←
                    Atomic.withClause info.toFnDecl
                        (←
                          elabContract (info.params ++ [(`result, info.result)] ++ primed) ensures?
                              extra)))
      if view.isPublic then
        refusePrivateMention view.id "postcondition" post
      addMpDef (name ++ `Post) (← inferType post) post (expose := true)

/-- Launch the asynchronous proof-attempt task for an `mp def`, proving `cost_le`, `events_le`,
`denote_eq`, `pre_of_isSome`, and then (after awaiting direct callees' pending proofs inside the
worker) `keeps`, `atomic`, `spec`, and the Core statements. -/
def proveMpDefBody (stx : Syntax) (view : MpDefView) (info : LocalFn) (body : List St)
    (hints : Array Atomic.LoopHint) (typed? : Option (Translate.Body × Expr × Expr))
    (costStmt? eventsStmt? : Option Expr) (stated hasKeeps tryAuto : Bool)
    (anchors : Array (Name × Expr)) : CommandElabM Unit := do
  let id := view.id
  let name := info.name
  let deferredNames :=
    #[name ++ `keeps, name ++ `atomic, name ++ `spec, name ++ `safe, name ++ `contract]
  runProofsAsync s!"elaborating proofs of {name}" name view.isPublic anchors deferredNames
      (anchorAct := do
      if let some stmt := costStmt? then
        proveCostLe name stmt
      if let some stmt := eventsStmt? then
        proveEventsLe name stmt
      if info.hasNormalForm && stated then
        if let some (b, _) := typed? then
          proveTypedDenote info b
      if stated then
        provePreOfSome info)
      (waitFns := info.callees) (stx? := some stx) (bodyAct := do
      -- `f.keeps` and the clause of atomicity are proved first, except for an effectful function
      -- that publishes `keeps`, where `f.spec` already includes `keepsClause` in `f.Post` and
      -- `f.keeps` is derived from `f.spec` afterwards (falling back to `keepsTactic` if needed)
      let keepsFromSpec := info.effectful && hasKeeps
      if !keepsFromSpec then
        if let some msg← withRef id (proveKeeps info.toFnDecl body) then
          logErrorAt id msg
      let atomicMsg ←
        if view.atomic then
          Atomic.prove info hints
        else
          pure none
      -- try to prove the specification of the normal form, then the Core statements
      let auto ←
        liftTermElabM do
            autoTactic info.toFnDecl (← loopWorlds (info.effectful && info.hasNormalForm) body)
                info.callees none (← collectAutoLoopMuts body)
      let mut specMsg ←
        if tryAuto then
          proveSpec info.toFnDecl (← Atomic.specTactic info.toFnDecl auto)
        else
          pure none
      if keepsFromSpec then
        if let some msg← withRef id (proveKeeps info.toFnDecl body) then
          logErrorAt id msg
        if tryAuto && specMsg.isSome && (← hasTheorem (info.name ++ `keeps)) then
          specMsg ← proveSpec info.toFnDecl (← Atomic.specTactic info.toFnDecl auto)
      -- what is left to `mp prove` is reported by it, so it gives no warning here
      let deferred := info.hasNormalForm && !tryAuto
      let coreMsgs ←
        if stated then
          proveCore info info.callees (if tryAuto then some auto else none)
        else
          recordUnstated info
      let msgs := atomicMsg.toList ++ specMsg.toList ++ coreMsgs
      let hint :=
        if specMsg.isSome then [m!"Prove the specification with `mp prove {id.getId} by …`."]
        else []
      unless msgs.isEmpty do
        -- with the specification proved, no later `mp prove` can prove `f.safe`, so it is an error
        if ← safeLeftWithSpec info then
          logErrorAt id m!"{MessageData.joinSep msgs "\n\n"}"
        else
          unless deferred do
            logWarningAt id m!"{MessageData.joinSep (msgs ++ hint) "\n\n"}")

@[command_elab mpDef]
def elabMpDef : CommandElab := fun stx =>
  failClosed do
    requireModule stx "mp def"
    liftCoreM (refuseTacticBlocks stx "mp def")
    let view ← MpDefView.read stx
    let id := view.id
    let name ← view.declName
    refuseTakenNames name
    -- a generic function is checked once, with its section variables as its parameters
    let generic ← genericVars (view.binders.push view.result)
    setGenericScope generic
    -- a label variable is in scope while the types are read, and erased with the labels
    let labelVars ← labelVars (view.binders.push view.result)
    let (info, body, ids) ←
      runTerm (!generic.isEmpty) <|
          withSealedBodies <|
          withLabelVars labelVars <|
          checkMpDef name view.binders view.result view.body view.ensures?.isSome view.inline
    let requires? ← liftMacroM (withSizeBounds info.params view.requires?)
    let instanceCalls ← liftCoreM takeInstances
    -- the writes to guarded places, and whether the function writes a frozen field
    let scan ← withRef id <| liftTermElabM (scanGuarded body)
    let info : LocalFn :=
      { info with
        generic, instanceCalls, instances := instanceCalls.map (·.request),
        body := { info.body with params := generic.map (·.2) }, writesFrozen := scan.writesFrozen }
    -- the body of a public `inline` function is part of its public declaration, which an importer
    -- substitutes, so it calls no private function
    if view.isPublic && view.inline then
      if let some c := info.callees.find? isPrivateName then
        throwErrorAt
            id m!"`{id.getId}` is public and marked `inline`, so importers substitute its \
        body, but the body calls `{privateToUserName c}`, which is private to this module; make \
        `{id.getId}` private, or `{privateToUserName c}` public"
            -- a function marked `inline` that the inliner never substitutes says why
    if view.inline then
      if let some reason := Inline.refusal info.body then
        logWarningAt id
            m!"`{id.getId}` is marked `inline`, but the inliner never substitutes a \
        call of it, because {reason}, so every call of it stays a call"
    -- a function that calls an extern, directly or through a callee, has an effect set and no
    -- pure normal form
    let info :=
      { info with
        effects := ← liftCoreM (effectSet name info.callees view.effects?)
        hasRequires := requires?.isSome
        atomic := view.atomic, hasEnsures := info.hasEnsures || view.atomic }
    let info := { info with body := { info.body with labels := coreLabelInfo (← getEnv) info } }
    let hints ←
      if view.atomic then
        liftTermElabM (withRef id (Atomic.check info ids body))
      else
        pure #[]
    -- an effectful function without a trace contract gets the trivial one, `ensures True`, and so a
    -- normal form, whose proofs cost little
    let (info, ensures?) ←
      if info.effectful && !info.hasEnsures && info.generic.isEmpty then
        pure ({ info with hasEnsures := true }, some (← `(True)))
      else
        pure (info, view.ensures?)
    -- a function that takes a writer states that the writer's end stays, as `writerFacts` adds
    let (info, ensures?) ←
      if !info.hasEnsures && info.params.any (isWriter info.params ·.1) then
        pure ({ info with hasEnsures := true }, some (← `(True)))
      else
        pure (info, ensures?)
    liftCoreM (refuseUntestedRequires name info.hasNormalForm body)
    if info.effectful && info.params.any (·.2 matches .slice true _ | .ref _ (.window _)) then
      throwErrorAt id "a function that calls an extern takes no exclusive slice or reader"
    -- the Core term, which importers do not see, and the signature and the contract over Lean
    -- values, which they do; a primed name in the contract is the final value of a `&mut`
    -- parameter
    elabMpDefContracts view info requires? ensures?
    let typed? ←
      if info.hasNormalForm then
        some <$> liftTermElabM (typedBody info ids body)
      else
        pure none
    if let some (_, nf) := typed? then
      if view.isPublic then
        liftTermElabM (refusePrivateMention id "type" nf.1)
      defineNormalForm info.toFnDecl nf
    let cost? := view.cost?
    if !generic.isEmpty && cost?.isSome then
      throwErrorAt id "the cost of a generic function is a function of its parameters, which `mp def` infers"
    let (info, costStmt?) ←
      if generic.isEmpty then
        let (info, stmt) ← declareCost info cost?
        pure (info, some stmt)
      else
        pure ({ info with genericCost := genericCostOf (← getEnv) info }, none)
    let (info, eventsStmt?) ← declareEvents info view.events?
    let stated := coreStated (← getEnv) info
    if stated then
      withNamedQuotContext name "statements" (defineCoreStatements info)
    if info.hasNormalForm && stated then
      withNamedQuotContext name "denote" (liftTermElabM (defineDenoteStatement info))
    let hasKeeps ← liftTermElabM (publishesKeeps info.toFnDecl)
    let info := { info with hasKeeps }
    modifyEnv fun env => addLocalFn env info
    let tryAuto := info.hasNormalForm && mp.autoProve.get (← getOptions)
    let mut anchors : Array (Name × Expr) := #[]
    if costStmt?.isSome then
      anchors := anchors.push (name ++ `cost_le, mkConst (name ++ `CostLe))
    if eventsStmt?.isSome then
      anchors := anchors.push (name ++ `events_le, mkConst (name ++ `EventsLe))
    if info.hasNormalForm && stated && typed?.isSome then
      anchors := anchors.push (name ++ `denote_eq, mkConst (name ++ `DenoteEq))
    if stated && !info.effectful then
      anchors :=
        anchors.push
          (name ++ `pre_of_isSome, ← withStdWP <| liftTermElabM (preOfSomeStatement info.toFnDecl))
    proveMpDefBody stx view info body hints typed? costStmt? eventsStmt? stated hasKeeps tryAuto
        anchors
    sealBodies info.toFnDecl
    setGenericScope []

/-- `tac` with each identifier that names the normal form `f` replaced by the definition that
holds its body, which the goals of `f`'s own proofs name. -/
def withBodyIdent (info : FnDecl) (tac : Syntax) : CommandElabM Syntax := do
  let hidden := hiddenName (← getEnv) info.name
  tac.replaceM fun s => do
      unless s.isIdent do
        return none
      let names ←
        try
          liftCoreM (resolveGlobalConst s)
        catch _ =>
          pure []
      return if names == [info.name] then some (mkCIdentFrom s hidden) else none

/-- Compute the non-callee pending functions that `mp prove name by proof` may reference (from
`Pre`/`Post` or `proof`), and whether `proof` may cite a `safe` or `contract` theorem. Any such
non-callee (or `safe`/`contract`) dependency is committed onto `mainEnv` before launching the
worker so later callers and EOI always see them in dependency order. -/
def proveExtraDeps (env : Environment) (name : Name) (callees : List Name) (proof : Syntax) :
    List Name × Bool :=
  let pending := pendingProofsExt.getState env
  let (refs, _) := scanDeclRefs proof
  let prePostRefs : NameSet :=
    Id.run do
      let envPriv := env.setExporting false
      let mut s : NameSet := {}
      for suf in [`Pre, `Post] do
        if let some ci := envPriv.find? (name ++ suf) then
          for n in ci.type.getUsedConstants do
            s := s.insert n
          if let some v := ci.value? (allowOpaque := true) then
            for n in v.getUsedConstants do
              s := s.insert n
      return s
  let extra :=
    pending.toList.filterMap fun (fn, _) =>
      if fn == name || callees.contains fn then none
      else
        if prePostRefs.contains fn then some fn
        else
          match privateToUserName fn with
          | .str _ short => if refs.contains short then some fn else none
          | _ => some fn
  let installAll := refs.contains "safe" || refs.contains "contract"
  (extra, installAll)

@[command_elab mpProve] def elabMpProve : CommandElab := fun stx => failClosed do
  requireModule stx "mp prove"
  let `(mp prove $id:ident by $proof:tacticSeq) := stx | throwUnsupportedSyntax
  let some decl ← liftCoreM (resolveFn? id)
    | throwErrorAt id "`{id.getId}` is not a Millipede function"
  let some info := findLocal? (← getEnv) decl.name
    | throwErrorAt id "`{decl.name}` is defined in another module, which proves its theorems"
  let name := info.name
  let tac ← `(tactic| ($(⟨← withBodyIdent info.toFnDecl proof⟩):tacticSeq))
  let (extra, installAll) := proveExtraDeps (← getEnv) name info.callees proof
  let mainFlush := (if installAll then info.callees ++ extra else extra).filter (· != name)
  unless mainFlush.isEmpty do
    commitPendingFor mainFlush
  let prevTask? := (pendingProofsExt.getState (← getEnv)).find? name
  let deferredNames := #[name ++ `spec, name ++ `safe, name ++ `contract]
  runProofsAsync s!"elaborating mp prove of {name}" name (!isPrivateName name) #[] deferredNames
      (anchorAct := pure ()) (waitFns := name :: info.callees) (stx? := some stx)
      (prevTask? := prevTask?) (bodyAct := do
    setGenericScope info.generic
    withOwnBodies info.toFnDecl do
      if !info.hasNormalForm || (info.effectful && (← hasTheorem (name ++ `spec))) then
        -- a function without a normal form, or an effectful one whose specification is proved, has
        -- its safety goal proved directly
        if let some msg ← tryProve (name ++ `safe) (pure (Lean.mkConst (name ++ `SafeGoal))) tac then
          throwErrorAt id msg
      else
        if ← hasTheorem (name ++ `spec) then
          throwErrorAt id "the specification of `{name}` is already proved"
        if let some msg ← proveSpec info.toFnDecl (← Atomic.specTactic info.toFnDecl tac) then
          throwErrorAt id msg
      let msgs ← if coreStated (← getEnv) info then proveCore info info.callees
        else recordUnstated info
      unless msgs.isEmpty do
        if ← safeLeftWithSpec info then
          logErrorAt id m!"{MessageData.joinSep msgs "\n\n"}"
        else
          logWarningAt id m!"{MessageData.joinSep msgs "\n\n"}"
    setGenericScope [])

end Millipede.Meta
