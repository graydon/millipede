module

public import Millipede.Meta.Normal
public import Millipede.Meta.Data
public import Millipede.Meta.Denote
public import Millipede.Meta.Linear
public import Millipede.Meta.Safe
public meta import Millipede.Meta.Normal
public meta import Millipede.Meta.Linear
public meta import Millipede.Meta.Data
public import Millipede.Meta.Foreign
public meta import Millipede.Meta.Foreign
public import Millipede.Meta.Translate
public meta import Millipede.Meta.Translate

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
  of a function with a `requires` clause tests it first.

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

Within its own module too, a function is seen through its declaration alone once `mp def` has
made its proofs. The body of `f` is held by a private definition with a hidden name, of which `f`
and `f.core` are aliases, and `mp def` ends by making all four irreducible, so `unfold f`,
`simp [f]`, `rfl` and `decide` reach no body. Only the proofs of `f`'s own theorems, made by
`mp def` or `mp prove f`, see it. Each proof is also checked again by the kernel with the bodies
of the module's other functions sealed as opaque constants, together with the lemmas of the
module it uses, so a proof that unfolds another function's body by any route is refused.

A proof may use a statement about another function, of this module or imported, only when it is
one of that function's contract theorems as `mp def` or `mp prove` made them, which an extension
records and publishes, or when it holds by definition with the bodies sealed, as an equation
lemma of `g.Agrees` does. Any other theorem about another function may have been proved from its
body, by its own module or by a module that imports it with `import all`, so it is refused
whatever its name. A theorem under the name of a contract theorem that `mp` did not make is not
recorded, and `mp` does not count it as proved.

The public part of the module holds no body, so an edit of a body that keeps the declaration
leaves it byte for byte as it was and Lake rebuilds no importer. Lean exports every lemma it
makes on demand, such as the equations of a definition or of a `match`, whatever its name, so
`mp def` adds the equation lemmas of each definition whose body is private itself, as private
theorems, and replaces each lemma that a proof made by a private copy. The public part also lists
the axioms each declaration depends on, so every normal form and theorem depends on the same
three.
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

/-- `mp def f (params) effects [c] requires P ensures Q cost N : T := body` defines a Millipede
function, and `mp def inline f …` one whose body its module's interface publishes. -/
syntax (name := mpDef) "mp " "def " (mpInline)? ident (ppSpace bracketedBinder)* (mpEffects)?
  (mpRequires)? (mpEnsures)? (mpCost)? " : " term " := " term : command

/-- `mp prove f by tac` proves the specification `f.spec` of a Millipede function. -/
syntax (name := mpProve) "mp " "prove " ident " by " tacticSeq : command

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

/-- The number of errors in a message log. -/
def errorCount (log : MessageLog) : Nat :=
  (log.reportedPlusUnreported.toList.filter (·.severity matches .error)).length

/-- Elaborate a command that `mp` generates, and fail when it logs an error or leaves a constant of
`defines` undeclared. `elabCommand` logs a failure instead of throwing it, so without this check
`mp` would go on to record a function whose generated declarations are missing or hold `sorry`. -/
def elabGenerated (cmd : Syntax) (defines : List Name := []) : CommandElabM Unit := do
  let before := errorCount (← get).messages
  elabCommand cmd
  if errorCount (← get).messages > before then
    throwError "`mp` could not make a declaration it generates, so the command is refused"
  for n in defines do
    unless (← getEnv).contains n do
      throwError "`mp` could not declare `{n}`, so the command is refused"

/-- Check that the definition `name`, which `mp` has just declared by elaborating a command, has
exactly the value that the term elaborator makes of `value` under `binders`, and the type `type?`
under them when it is given, or else that value's type. A command macro can rewrite the
declaration `elabGenerated` elaborates before it is elaborated, but not this term, which is
elaborated directly; so a statement that `mp` records or trusts as its own (`g.Agrees`,
`g.coreSpec`, `g.specs`, `g.SafeGoal`, `g.Contract`, `g.DenoteEq`, `g.CostLe`, a program's
statements) is the one `mp` built. A term macro would change both alike, which is why
`requireModule` refuses every `mp` command while one that `mp` does not admit is in force. -/
def checkGenerated (name : Name) (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (value : Term) (type? : Option Term := none) : CommandElabM Unit := liftTermElabM do
  let (expected, type?) ← Term.elabBinders binders fun xs => do
    let ty? ← type?.mapM fun t => Term.elabType t
    let v ← Term.elabTermAndSynthesize value ty?
    let ty? ← ty?.mapM fun ty => do mkForallFVars xs (← instantiateMVars ty)
    return (← mkLambdaFVars xs (← instantiateMVars v), ty?)
  let expected ← instantiateMVars expected
  let type ← match type? with
    | some ty => pure ty
    | none => inferType expected
  let some (.defnInfo info) := ((← getEnv).setExporting false).find? name
    | throwError "`mp` could not find the definition `{name}` it generated, so the command is \
        refused"
  unless info.levelParams.isEmpty && info.value == expected && info.type == type do
    throwError "`{name}` is not the definition `mp` generated (a macro changed it), so the \
      command is refused"

/-- Run the command `x` so that it records nothing when it fails: the environment is restored to
what it was before `x`, so a failed `mp` command leaves no record of a function, a contract or a
unit behind. -/
def failClosed (x : CommandElabM Unit) : CommandElabM Unit := do
  let env ← getEnv
  try x catch ex =>
    setEnv env
    throw ex

/-- Run `x` with the bodies of the function `info` visible, for the proofs of its own theorems:
the constants that hold them are semireducible within a scope that ends with `x`. -/
def withOwnBodies {α : Type} (info : FnDecl) (x : CommandElabM α) : CommandElabM α := do
  pushScope
  let sealedNames ← (bodyConsts (← getEnv) info).filterM fun n =>
    return (← getReducibilityStatus n) == .irreducible
  let ids := sealedNames.toArray.map mkCIdent
  try
    unless ids.isEmpty do elabGenerated (← `(attribute [local semireducible] $ids*))
    x
  finally popScope

/-- Make the bodies of the function `info` irreducible, once the proofs of its theorems are
made, so that no later command sees them. -/
def sealBodies (info : FnDecl) : CommandElabM Unit := do
  let ids := (bodyConsts (← getEnv) info).toArray.map mkCIdent
  elabGenerated (← `(attribute [irreducible] $ids*))

/-- The axioms `propext`, `Classical.choice` and `Quot.sound`. The public part of a module lists the
axioms that each of its declarations depends on, computed from the private bodies too, so `mp def`
makes every normal form and every theorem it proves depend on these three, whatever the body or
the tactic, and an edit of a body leaves the list as it was. No body or proof here uses any other
axiom. -/
def standardAxioms : List Expr :=
  [Lean.mkConst ``propext, Lean.mkConst ``Classical.choice [.one], Lean.mkConst ``Quot.sound [.one]]

/-- `e` with the standard axioms bound in unused `let`s in front of it. -/
def withStandardAxioms (e : Expr) : MetaM Expr :=
  standardAxioms.foldrM (init := e) fun ax body => do
    return mkLet `_axiom (← inferType ax) ax body (nondep := true)

/-- `e` without the `let`s of the standard axioms in front of it. -/
def dropAxiomLets : Expr → Expr
  | e@(.letE _ _ v body _) =>
    if standardAxioms.contains v && !body.hasLooseBVars then dropAxiomLets body else e
  | e => e

/-- Add the equation lemmas `name.eq_1` and `name.eq_def` of the definition `name`, whose body is
private, as private theorems which say that `name` applied to its parameters equals its body.
`simp`, `rw`, `unfold` and `vcgen` find them under these names and use them. Without them, Lean
would make the same lemmas when a proof first unfolds `name`, and it exports a lemma made that
way into the public part of the module with the body in its statement, so an edit of the body
would rebuild every importer. -/
def addEqnLemmas (name : Name) : MetaM Unit := withoutExporting do
  let some (.defnInfo info) := (← getEnv).find? name
    | throwError "`{name}` is not a definition"
  let type ← lambdaTelescope info.value fun xs body => do
    mkForallFVars xs (← mkEq (mkAppN (mkConst name) xs) (dropAxiomLets body))
  let value ← lambdaTelescope info.value fun xs _ => do
    mkLambdaFVars xs (← mkEqRefl (mkAppN (mkConst name) xs))
  for suffix in ["eq_1", "eq_def"] do
    let thm := mkEqLikeNameFor (← getEnv) name suffix
    addDecl <| .thmDecl { name := thm, levelParams := [], type, value }
    inferDefEqAttr thm

/-- Run `x`, which generates the declarations of the function `name`, in a quotation context
named after `name` and `part` only. The hygienic names in what `x` generates are then the same
whatever the text of the command, so an edit of a body leaves the public statements as they
were. -/
def withNamedQuotContext (name : Name) (part : String) (x : CommandElabM Unit) :
    CommandElabM Unit :=
  withInitQuotContext (some (hash (name.str part))) x

/-- The loops of a block, in the order `vcgen` meets them, each with the number of variables it
carries when it carries the world, as a loop of an effectful function that calls the world does. -/
partial def loopWorlds (effectful : Bool) (b : List St) : MetaM (List (Option Nat)) :=
  b.foldlM (init := []) fun acc st => return acc ++ (← match st with
    | .ite _ t e => return (← loopWorlds effectful t) ++ (← loopWorlds effectful e)
    | .loop _ _ _ _ _ _ body => do
      let world := effectful && (← (blockCallees body).anyM isEffectful)
      let here := if world then some ((loopCarried body).size + 1) else none
      return here :: (← loopWorlds effectful body)
    | _ => pure [])

/-- The lemmas that evaluate an extern call that passes and returns scalars, at a width that is
known, and read what the specification of an effectful function says of the world. -/
def effectLemmas : Array Name :=
  Safe.safeLemmas ++ #[``Millipede.Effect.externResult_unit, ``Millipede.Core.scalarWords,
    ``Millipede.Core.Scalar.size, ``Millipede.World.callExtern, ``Millipede.Core.Scalar.bytes,
    ``Millipede.Core.Width.bytes, ``Millipede.Core.Width.w32, ``Millipede.Core.Width.w64,
    ``Millipede.Data.toVal_u64, ``Millipede.Data.toVal_u8, ``Millipede.Data.toVal_bool,
    ``Millipede.Data.toVal_unit, ``Prod.mk.injEq, ``List.append_assoc, ``List.cons_append,
    ``List.nil_append, ``List.append_cancel_left_eq, ``exists_eq_left', ``exists_eq_left,
    ``Option.some.injEq, ``exists_eq', ``and_true, ``true_and, ``ite_true, ``ite_false,
    ``Nat.reduceDiv, ``Nat.reduceLT, ``Nat.reduceLeDiff, ``List.length_cons, ``List.length_nil,
    ``Millipede.Trace.Calls, ``Millipede.Effect.exists_toNat_u64,
    ``Millipede.Effect.exists_toNat_u8, ``Nat.mod_lt, ``Nat.reducePow, ``UInt64.toNat_inj,
    ``Millipede.Core.Val.scalar.injEq]

/-- The lemmas that read a goal about the world after a call, once its appends are regrouped to
the right: the events that a world extends another by found. -/
def worldLemmas : Array Name :=
  #[``List.cons_append, ``List.nil_append, ``List.append_cancel_left_eq,
    ``exists_eq_left', ``exists_eq', ``exists_eq_left, ``and_true, ``true_and,
    ``List.self_eq_append_right, ``List.append_right_eq_self, ``exists_eq,
    ``List.length_append, ``List.length_cons, ``List.length_nil, ``Millipede.Trace.always_append,
    ``Millipede.Trace.always_cons, ``Millipede.Trace.always_nil, ``Millipede.Trace.Calls]

/-- The binders of the arguments of a call of the extern `g`. -/
def externBinders (g : FnDecl) : TermElabM (Array (TSyntax ``Lean.Parser.Term.funBinder)) :=
  (g.params.toArray.zipIdx).mapM fun ((_, ty), k) => do
    `(Lean.Parser.Term.funBinder| ($(mkIdent (.mkSimple s!"__mp_y{k}")) : $(← ty.lean)))

/-- The triple of a call of the extern `c`, whose declaration is `g`, at the run's context
`__mp_ctx`, the arguments `__mp_y0 …` and the world `__mp_w`: the statement and proof that a call
gives back one event of the extern's name, and for a word or a byte the answer's number modulo its
size, when the result has one of those types, and `Effect.extern_triple` in any case. The extern
call is evaluated at each width in turn, so that the goals of a caller's proof hold only its
event. -/
def externTriple (c : Name) (g : FnDecl) : TermElabM (Option (Option (Term × Term) × Term)) := do
  let some callee := g.extern? | return none
  let ys := (Array.range g.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
  let (calleeTerm, name) ← match callee with
    | .externC sym => pure (← `(Millipede.Core.Callee.externC $(quote sym)),
        ← `(Millipede.ExternName.cfn $(quote sym)))
    | .syscall n => pure (← `(Millipede.Core.Callee.syscall $(quote n)),
        ← `(Millipede.ExternName.syscall $(quote n)))
    | .fn _ => return none
  let (b, ctx, v, e) := (mkIdent `__mp_b, mkIdent `__mp_ctx, mkIdent `__mp_v, mkIdent `__mp_e)
  let sig := mkCIdent (c ++ `sig)
  let enc ← `(fun ($b : $(← g.result.lean)) => (Millipede.Data.toVal $b, []))
  let generic ← `(@Millipede.Effect.extern_triple _ $ctx $calleeTerm $sig [$vals,*] __mp_w $enc
    $name (fun _ _ => rfl))
  let result? : Option Term ← match g.result with
    | .scalar .u64 => pure (some (← `(($v).1.toNat = ($e).answer.result % 2 ^ 64)))
    | .scalar .u8 => pure (some (← `(($v).1.toNat = ($e).answer.result % 2 ^ 8)))
    | .unit => pure (some (← `(True)))
    | _ => pure none
  let some result := result? | return some (none, generic)
  let post ← `(∃ $e:ident : Millipede.Event, ($v).2 = __mp_w ++ [$e] ∧ ($e).call.name = $name ∧
    $result)
  let evalExtern ← Denote.simpArgs (effectLemmas.push (c ++ `sig))
  let split ← `(tactic| rcases $ctx:ident with ⟨⟨_, __mp_h | __mp_h⟩, _, _⟩)
  let atWidths ← `(tactic| ($split <;> subst __mp_h <;>
    simp (disch := first | omega | decide) [$evalExtern,*] at * <;> grind))
  let binders ← externBinders g
  let forallBinders ← (g.params.toArray.zipIdx).mapM fun ((_, ty), k) => do
    `(bracketedBinder| ($(mkIdent (.mkSimple s!"__mp_y{k}")) : $(← ty.lean)))
  let stmt ← `(∀ ($ctx : Millipede.Core.Ctx) $forallBinders* (__mp_w : Millipede.World),
    Std.WP.Triple (Millipede.Effect.call $ctx $calleeTerm $sig [$vals,*] __mp_w $enc) True
      (fun $v:ident => $post) Lean.Order.bot)
  let proof ← `(fun ($ctx : Millipede.Core.Ctx) $binders* (__mp_w : Millipede.World) =>
    Millipede.Effect.triple_weaken (pre' := True) $generic (fun _ => by $atWidths:tactic)
      (fun $v:ident __mp_hv => by
        obtain ⟨__mp_r, __mp_hr, __mp_he, __mp_hw⟩ := __mp_hv
        show $post
        revert __mp_hr __mp_he __mp_hw
        $atWidths:tactic))
  return some (some (stmt, proof), generic)

/-- The hypotheses of the proof of an effectful function's specification about its calls of the
world, with the tactics that make them: for each effectful callee `g` among `callees`, the triple
`Effect.call_triple` of a call of `g` in the normal form, from the fact that the run's environment
meets `g.coreSpec`. Each triple also gives a fact for `grind`, last, that a result of the call
meets the triple's postcondition where its precondition holds, which reads the hypothesis of
`Spec.bind_ite` as `joinFacts` does. -/
def effectHyps (info : FnDecl) (callees : List Name) :
    TermElabM (Array (TSyntax `tactic) × Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ×
      Array Ident × Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let env ← getEnv
  let mut setup := #[]
  let mut hyps := #[]
  let mut externs := #[]
  let mut facts := #[]
  for c in callees.eraseDups do
    let some g := findFn? env c | continue
    let ys := (Array.range g.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
    let fact (hyp : Ident) : TermElabM (TSyntax `tactic × TSyntax ``Lean.Parser.Tactic.grindParam) :=
      do
      let d := mkIdent (hyp.getId.appendAfter "_post")
      return (← `(tactic| have $d := fun $ys* __mp_w __mp_a __mp_hx __mp_hp =>
          Millipede.Triple.post_of_eq_some __mp_a ($hyp $ys* __mp_w) (fun _ => __mp_hp) __mp_hx),
        ← `(Lean.Parser.Tactic.grindParam| → ($d)))
    if g.extern?.isSome then
      -- an extern's call is read with the triple `mp extern` proved of it, `e.triple`, or else
      -- with `Effect.extern_triple`
      let hyp := mkIdent (.mkSimple s!"__mp_fx{hyps.size}")
      let ctx := mkIdent `__mp_ctx
      let triple ← if env.contains (c ++ `triple) then `($(mkCIdent (c ++ `triple)) $ctx)
        else match ← externTriple c g with
          | some (_, generic) => `(fun $(← externBinders g)* (__mp_w : Millipede.World) =>
              $generic)
          | none => continue
      setup := setup.push (← `(tactic| have $hyp:ident := $triple))
      hyps := hyps.push (← `(Lean.Parser.Tactic.simpLemma| $hyp:ident))
      externs := externs.push hyp
      facts := facts.push (← fact hyp)
      continue
    unless g.effectful && g.generic.isEmpty && g.hasEnsures do continue
    let hyp := mkIdent (.mkSimple s!"__mp_fx{hyps.size}")
    let binders ← (ys.zip g.params.toArray).mapM fun (y, (_, ty)) => do
      `(bracketedBinder| ($y : $(← ty.lean)))
    let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
    let finals := (finalsOf g.params).map (·.2)
    let tys ← (g.result :: finals).toArray.mapM (·.lean)
    let outTy ← tys.pop.foldrM (init := tys.back!) fun t acc => `($t × $acc)
    let b := mkIdent `__mp_b
    let outs ← tupleParts b finals.length
    let finalVals ← outs[1:].toArray.mapM fun t => `(Millipede.Data.toVal $t)
    let v := mkIdent `__mp_v
    let vOuts ← tupleParts (← `(($v).1)) finals.length
    let tuple ← if ys.isEmpty then `(()) else if ys.size == 1 then pure ys[0]!
      else `(($(ys[0]!), $(ys[1:].toArray),*))
    let preId := mkCIdent (c ++ `Pre)
    let pre : Term ← if ys.isEmpty then pure preId else `($preId $ys*)
    let ctx := mkIdent `__mp_ctx
    let meets := mkIdent `__mp_meets
    let stmt ← `(∀ $binders* (__mp_w : Millipede.World), Std.WP.Triple
      (Millipede.Effect.call $ctx (Millipede.Core.Callee.fn $(quote g.sym)) $(mkCIdent (c ++ `sig))
        [$vals,*] __mp_w (fun ($b : $outTy) => (Millipede.Data.toVal $(outs[0]!), [$finalVals,*])))
      ($pre ∧ Millipede.Core.Sig.admitsArgs $(mkCIdent (c ++ `sig)) ($ctx).width [$vals,*] = true)
      (fun $v => ∃ __mp_ev, ($v).2 = __mp_w ++ __mp_ev ∧
        $(mkCIdent (c ++ `Post)) $ys* $vOuts* __mp_w __mp_ev ($ctx).width) Lean.Order.bot)
    let specs := mkCIdent (info.name ++ `specs)
    let exactTac ← `(tactic| (intro __a __b __h; first
      | exact Subsingleton.elim __a __b
      | (simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and, Millipede.Data.toVal_u64,
          Millipede.Data.toVal_u8, Millipede.Data.toVal_bool, Millipede.Data.toVal_usize] at __h
         grind [UInt64.toNat_inj, UInt8.toNat_inj])))
    setup := setup.push (← `(tactic| have $hyp:ident : $stmt := fun $ys* __mp_w =>
      Millipede.Effect.call_triple (vals := fun _ => _)
        ($meets $(quote g.sym) $(mkCIdent (c ++ `coreSpec)) (by simp [$specs:ident]))
        (by skip; $exactTac:tactic)
        $tuple __mp_w))
    hyps := hyps.push (← `(Lean.Parser.Tactic.simpLemma| $hyp:ident))
    externs := externs.push hyp
    facts := facts.push (← fact hyp)
  return (setup ++ facts.map (·.1), hyps, externs, facts.map (·.2))

/-- What `grind` needs to read the hypothesis `x = some r` that `Spec.bind_ite` gives about the
result `r` of an `if` `x`: the checked operations of `f`'s body, unfolded, and for each callee `g`
of `callees` with a specification, a local fact that `g`'s result meets `g.Post`, which `grind`
uses forward from an equation `g … = some _`. The facts cite only `g.spec` and `g.pre_of_isSome`. -/
def joinFacts (info : FnDecl) (callees : List Name) :
    TermElabM (Array (TSyntax `tactic) × Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let env ← getEnv
  let used := ((env.find? (hiddenName env info.name)).bind (·.value?)).map (·.getUsedConstants)
  -- `grind` unfolds a reducible operation by itself and refuses it as a parameter
  let ops ← (used.getD #[]).filterM fun n =>
    return (`Millipede.Op).isPrefixOf n && (← getReducibilityStatus n) != .reducible
  let mut params ← (ops.push ``Option.bind_eq_some_iff).mapM fun n =>
    `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)
  let mut haves := #[]
  for c in callees.eraseDups do
    unless env.contains (c ++ `spec) && env.contains (c ++ `pre_of_isSome) &&
      (findFn? env c).any (·.generic.isEmpty) do continue
    let xs := ((findFn? env c).map (·.params.toArray)).getD #[] |>.mapIdx fun i _ =>
      mkIdent (.mkSimple s!"__mp_x{i}")
    let app (n : Name) : TermElabM Term :=
      if xs.isEmpty then pure (mkCIdent (c ++ n)) else `($(mkCIdent (c ++ n)) $xs*)
    let (spec, pre) := (← app `spec, ← app `pre_of_isSome)
    let h := mkIdent (.mkSimple s!"__mp_post{haves.size}")
    haves := haves.push (← `(tactic| have $h := fun $xs* __mp_a =>
      Millipede.Triple.post_of_eq_some __mp_a $spec $pre))
    params := params.push (← `(Lean.Parser.Tactic.grindParam| → ($h)))
  return (haves, params)

/-- `mp_first_error tac` runs `tac` without error recovery, so that `all_goals` and `<;>` in it stop
at the first goal that fails, with its error, rather than trying the remaining goals. -/
elab "mp_first_error " tac:tactic : tactic =>
  withReader ({ · with recover := false }) (Lean.Elab.Tactic.evalTactic tac)

/-- The tactic that `mp def` tries on a specification, stated of the definition that holds the
body: `decide` for a function without parameters, else `vcgen` with the invariant `True` for each
of the `loops` loops, then `grind` with the contracts of the function and of its `callees`. `vcgen`
reads each `if` followed by more statements with `Spec.bind_ite`, so the conditions grow linearly
with the number of `if`s in sequence, and `grind` gets `joinFacts` and the facts of `effectHyps`.
The tactic stops at the first condition that `grind` cannot prove. `grind` leaves its proofs in
place rather than in auxiliary theorems, whose statements would name the callees of an `if`'s
result, which `checkSealed` refuses. A loop carries the world first when `worldFirst` holds, as in
a typed term's normal form, and last otherwise. -/
def autoTactic (info : FnDecl) (loops : List (Option Nat)) (callees : List Name)
    (worldFirst : Bool) : TermElabM (TSyntax `tactic) := do
  let f := mkCIdent (hiddenName (← getEnv) info.name)
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  let env ← getEnv
  let contracts := (callees.eraseDups.filter (fun c => env.contains (c ++ `Pre))).flatMap fun c =>
    [mkCIdent (c ++ `Pre), mkCIdent (c ++ `Post)]
  let contracts := contracts.toArray
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.grindParam) ← (#[pre, post] ++ contracts ++
      #[mkCIdent ``Millipede.Range.bounds_of_split, mkCIdent ``Millipede.sizeMax]).mapM fun i =>
    `(Lean.Parser.Tactic.grindParam| $i:ident)
  -- a loop that carries the world keeps it an extension of the world before the call; a typed
  -- term's normal form carries it first, and one in `do` notation last
  let invTerms ← loops.toArray.mapM fun
    | none => `(fun _ _ _ => True)
    | some k => do
      let s := mkIdent `__mp_s
      let world ← if worldFirst then `(($s).2.1)
        else (List.range (k - 1)).foldlM (init := ← `(($s).2)) fun t _ => `(($t).2)
      `(fun _ _ $s:ident => ∃ __mp_ev, $world = $(mkIdent `__mp_world) ++ __mp_ev)
  let invs ← invTerms.mapM fun t => `(Lean.Parser.Tactic.invariantDotAlt| · $t:term)
  -- an effectful function's calls of the world are read with their triples
  let (fxSetup, fxHyps, fxIds, fxFacts) ← if info.effectful then effectHyps info callees
    else pure (#[], #[], #[], #[])
  let assoc := mkCIdent ``List.append_assoc
  let appendNil := mkCIdent ``List.append_nil
  let lemmas := lemmas ++ #[← `(Lean.Parser.Tactic.grindParam| $assoc:ident),
    ← `(Lean.Parser.Tactic.grindParam| $appendNil:ident)]
  -- a statement after an `if` is verified once, from the `if`'s result, rather than once in each
  -- branch; what follows a join that gives back the world is read with `Effect.bindJoin_triple`,
  -- so that it holds the world as the world before the join followed by events
  let vcArgs := fxHyps ++ #[← `(Lean.Parser.Tactic.simpLemma| Millipede.Spec.bind_ite),
    ← `(Lean.Parser.Tactic.simpLemma| Millipede.Effect.bindJoin_triple)]
  let (haves, joinParams) ← joinFacts info callees
  let lemmas := lemmas ++ joinParams ++ fxFacts
  let grind ← `(tactic| grind (abstractProof := false) [$lemmas,*])
  let vc ← if loops.isEmpty then
      `(tactic| vcgen [$f:ident, $pre:ident, $post:ident, $vcArgs,*])
    else
      `(tactic| vcgen [$f:ident, $pre:ident, $post:ident, $vcArgs,*] invariants $invs*)
  if info.effectful then
    let worldArgs ← Denote.simpArgs worldLemmas
    let worldIds := worldLemmas.map mkCIdent
    -- the arguments of the calls of effectful functions are admitted, as the function's own are
    let sigs := (callees.eraseDups.filter fun c => (findFn? env c).any (·.effectful)).map (· ++ `sig)
    let admitArgs ← Denote.simpArgs (Safe.calleeLemmas ++ #[info.name ++ `sig, ``Millipede.Data.ty,
      ``Millipede.Core.Ty.admits, ``Millipede.Data.toVal_usize, ``Millipede.Data.toVal_u8,
      ``Millipede.Data.toVal_bool, ``Millipede.toNat_lt_u8] ++ sigs.toArray)
    let ctx := mkIdent `__mp_ctx
    -- the hypothesis that the arguments are admitted is read before `vcgen`, and afterwards only
    -- the goals are, so that the calls in the hypotheses of `Spec.bind_ite` keep the arguments that
    -- the facts of `effectHyps` name
    let tacs := #[← `(tactic| intro $ctx $(mkIdent `__mp_meets) $(mkIdent `__mp_world)),
        ← `(tactic| intros), ← `(tactic| (try simp (disch := omega) only [$admitArgs,*] at *))] ++
      fxSetup ++ haves ++
      -- the goals `vcgen` leaves no longer need the triples, which would slow `grind` down
      #[← `(tactic| $vc:tactic)] ++
      -- `vcgen` may meet a loop more than once, on each path to it, and its copies take the
      -- invariant of the loops given
      (← invTerms.toList.reverse.mapM fun t => `(tactic| all_goals (try exact $t:term))).toArray ++
      #[← `(tactic| all_goals ((try clear $fxIds* $(mkIdent `__mp_meets)) <;> mp_split_hyps <;>
          (try mp_simp_facts [$post:ident, $worldIds,*]) <;> (try subst_vars) <;>
          (try simp only [↓ List.append_assoc, $worldArgs,*]) <;>
          (try simp (disch := omega) only [$admitArgs,*]) <;> $grind:tactic))]
    return ← `(tactic| mp_first_error ($tacs;*))
  let tacs := haves.push (← `(tactic| ($vc <;> $grind:tactic)))
  `(tactic| (intros; first
      | (simp only [$f:ident, $pre:ident, $post:ident]; decide)
      | mp_first_error ($tacs;*)))

/-- The names of the parameters of a function as identifiers. -/
def FnDecl.paramIdents (info : FnDecl) : Array Ident :=
  info.params.toArray.map fun (x, _) => mkIdent x

/-- The `&mut` parameters of a function, whose final values it gives back, with the types of their
final values. -/
def FnDecl.finals (info : FnDecl) : List (Name × MTy) := finalsOf info.params

/-- The parameters of a function as binders of the normal form. -/
def paramBinders (params : List (Name × MTy)) : TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  params.toArray.mapM fun (x, ty) => do `(bracketedBinder| ($(mkIdent x) : $(← ty.lean)))

/-- The callees among `callees` that call no extern, whose normal forms a normal form calls. -/
def pureCallees (env : Environment) (callees : List Name) : List Name :=
  callees.filter fun c => !(findFn? env c).any (·.effectful)

/-- Whether the function has a normal form: every function that calls no extern, and one that
does when it is not generic and has an `ensures` clause, which states its trace contract. A
function whose body a typed term covers has the clause `ensures True` when it states none. The
proofs about the normal form in `do` notation of an effectful function cost more than the
evaluation of its Core term that proves its safety, so a function that a typed term does not
cover and without a trace contract does without them. -/
def FnDecl.hasNormalForm (info : FnDecl) : Bool :=
  !info.effectful || (info.generic.isEmpty && info.hasEnsures)

/-- The variables a normal form takes before the parameters: for an effectful function, the
context of the run and the world before the call. -/
def FnDecl.worldIdents (info : FnDecl) : Array Ident :=
  if info.effectful then #[mkIdent `__mp_ctx, mkIdent `__mp_world] else #[]

/-- The arguments of the normal form: the run's context and the world, for an effectful
function, then the parameters. -/
def FnDecl.nfArgs (info : FnDecl) : Array Ident := info.worldIdents ++ info.paramIdents

/-- The binders of the normal form before the parameters'. -/
def FnDecl.worldBinders (info : FnDecl) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  if info.effectful then
    return #[← `(bracketedBinder| ($(mkIdent `__mp_ctx) : Millipede.Core.Ctx)),
      ← `(bracketedBinder| ($(mkIdent `__mp_world) : Millipede.World))]
  return #[]

/-- The names that the `ensures` clause of an effectful function may use besides its values: the
world before the call, `trace`, the events the call appends, `events`, and the width of a word,
`width`, with their types. -/
def traceNames : TermElabM (List (Name × Expr)) := do
  return [(`trace, mkConst ``Millipede.World),
    (`events, mkApp (mkConst ``List [.zero]) (mkConst ``Millipede.Event)),
    (`width, mkConst ``Millipede.Core.Width)]

/-- The term that a contract reads a value of type `ty` as: a word or a byte as its natural number,
and anything else as itself. -/
def contractView (ty : MTy) (v : Expr) : Expr :=
  match ty with
  | .scalar .u64 | .ref _ (.scalar .u64) => mkApp (mkConst ``UInt64.toNat) v
  | .scalar .u8 | .ref _ (.scalar .u8) => mkApp (mkConst ``UInt8.toNat) v
  | _ => v

/-- The Lean type that a contract reads a value of type `ty` as. -/
def contractViewTy (ty : MTy) : TermElabM Expr := do
  match ty with
  | .scalar .u64 | .scalar .u8 | .ref _ (.scalar .u64) | .ref _ (.scalar .u8) => pure (mkConst ``Nat)
  | _ => elabType (← ty.lean)

/-- Elaborate a contract over the values `vars` as a function of them into `Prop`. Inside the
contract each word or byte reads as its natural number. -/
def elabContract (vars : List (Name × MTy)) (prop? : Option Term)
    (extra : List (Name × Expr) := []) : TermElabM Expr := do
  -- each type is elaborated with the values before it in scope, which the type of a slice's or a
  -- cursor's final value names
  let typeOf (ty : MTy) : Array Expr → TermElabM Expr := fun _ => do elabType (← ty.lean)
  let decls : List (Name × (Array Expr → TermElabM Expr)) :=
    (vars.map fun (x, ty) => (x, typeOf ty)) ++ extra.map fun (x, t) => (x, fun _ => pure t)
  withLocalDeclsD decls.toArray fun real => do
    let viewDecls : Array (Name × (Array Expr → TermElabM Expr)) :=
      vars.toArray.map fun (x, ty) => (x, fun _ => contractViewTy ty)
    withLocalDeclsD viewDecls fun views => do
      let body ← match prop? with
        | some p => do
          let e ← elabTermEnsuringType p (some (mkSort .zero))
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        | none => pure (mkConst ``True)
      let viewVals := (vars.zip real.toList).toArray.map fun ((_, ty), v) => contractView ty v
      let body := body.replaceFVars views viewVals
      mkLambdaFVars real body

/-- Add a definition made by `mp def`, with its realizations enabled. An importing module sees
its value only when `expose` holds, and otherwise only its type. It is compiled only when
`compile` holds: the compiled code of a module is loaded by every module that imports it with
`meta import`, so a definition that holds a body, which only proofs and the module itself read,
is added to the kernel alone. -/
def addMpDef (name : Name) (type value : Expr) (expose : Bool := false) (compile : Bool := true)
    (unfoldLast := false) : TermElabM Unit := do
  -- a definition with opaque hints is unfolded after any other, so that the kernel compares a
  -- call of a function by its arguments before it looks into the function's body
  let hints := if unfoldLast then .opaque else .abbrev
  withExporting (isExporting := expose) do
    let decl := .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }
    if compile then addAndCompile decl else addDecl decl
  enableRealizationsForConst name
  unless expose do addEqnLemmas name

/-- An identifier for the declaration with the full name `name`, which a generated command
defines at that name whatever namespace is open. -/
def rootIdent (name : Name) : Ident := mkIdent (`_root_ ++ name)

/-- The statement `f.spec` of a function: for all arguments, and for every value of the
parameters of a generic function, the normal form meets the postcondition when the precondition
holds. The proofs of the function's own theorems state it of the definition `fn` that holds the
body. -/
def specStatement (info : FnDecl) (fn : Ident := mkCIdent info.name) : TermElabM Term :=
  withParamsOf info do
  let binders ← paramBinders info.params
  let xs := info.paramIdents
  let f := fn
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  let r := mkIdent `__mp_r
  if info.effectful then
    -- for every run whose callees meet their contracts, and every world before the call, the
    -- world after it extends it by the events the postcondition names
    let parts ← tupleParts r (info.finals.length + 1)
    let ctx := mkIdent `__mp_ctx
    let world := mkIdent `__mp_world
    let events := mkIdent `__mp_events
    let post ← `(fun $r:ident => ∃ $events:ident, $(parts.back!) = $world ++ $events ∧
      $post $xs* $(parts.pop)* $world $events ($ctx).width)
    let specs := mkCIdent (info.name ++ `specs)
    let preXs : Term ← if xs.isEmpty then pure pre else `($pre $xs*)
    let vals ← xs.mapM fun x => `(Millipede.Data.toVal $x:ident)
    -- for arguments of the signature's types, as every call passes
    return ← `(∀ ($ctx : Millipede.Core.Ctx), ($ctx).env.Meets ($ctx).width $specs →
      ∀ ($world : Millipede.World) $binders*,
      Millipede.Core.Sig.admitsArgs $(mkCIdent (info.name ++ `sig)) ($ctx).width [$vals,*] = true →
      Std.WP.Triple ($f $ctx $world $xs*)
        $preXs $post Lean.Order.bot)
  let parts ← tupleParts r info.finals.length
  -- a generic function's specification holds for every value of its parameters
  forallParams info (← if binders.isEmpty then
    `(Std.WP.Triple $f ($pre) (fun $r:ident => $post $parts*) Lean.Order.bot)
  else
    `(∀ $binders*, Std.WP.Triple ($f $xs*) ($pre $xs*) (fun $r:ident => $post $xs* $parts*)
        Lean.Order.bot))

/-- `f` applied to the arguments `xs`, which is `f` itself when there are none. -/
def appIdents {m : Type → Type} [Monad m] [MonadQuotation m] (f : Ident) (xs : Array Ident) :
    m Term :=
  if xs.isEmpty then pure f else `($f $xs*)

/-- The statement `f.pre_of_isSome`: where the normal form `f` gives a result, the precondition
`f.Pre` held of the arguments. A caller reads a callee's contract at a call with it. -/
def preOfSomeStatement (info : FnDecl) : TermElabM Term := withParamsOf info do
  let binders ← paramBinders info.params
  let xs := info.paramIdents
  let f := mkCIdent info.name
  let pre := mkCIdent (info.name ++ `Pre)
  -- a generic function's holds for every value of its parameters
  forallParams info (← if binders.isEmpty then `(($f).isSome = true → $pre)
    else `(∀ $binders*, ($f $xs*).isSome = true → $pre $xs*))

/-- Run `x` with the scoped instances of `Std.WP` active, which make `Prop` the assertion lattice
of triples, as `open Std.WP` would. -/
def withStdWP {α : Type} (x : CommandElabM α) : CommandElabM α := do
  pushScope
  activateScoped `Std.WP
  try x finally popScope

/-- The constants that `e` uses and `before` lacks, looked up in `after`, each listed after the
new constants it uses, or `none` when one of them is not a definition or a theorem. -/
partial def newConstants (before after : Environment) (e : Expr)
    (acc : NameSet × Array ConstantInfo := ({}, #[])) : Option (NameSet × Array ConstantInfo) :=
  e.getUsedConstants.foldlM (init := acc) fun (seen, order) c => do
    if seen.contains c || before.contains c then return (seen, order)
    let info ← after.find? c
    let value ← match info with
      | .defnInfo d => some d.value
      | .thmInfo t => some t.value
      | _ => none
    let acc ← newConstants before after info.type (seen.insert c, order)
    let (seen, order) ← newConstants before after value acc
    return (seen, order.push info)

/-- Replace `value`'s uses of the constants that a tactic added since `before` by private copies,
and set the environment back to `before` with only those copies added. Lean adds the lemmas a
tactic realizes on demand under reserved names, such as the equations and splitter of a `match`
or the equations of a library function, and exports each into the public part of the module
whatever its name, so the public part would depend on which lemmas the proofs of the bodies
needed. A copy is named after its original with the suffix `_mp`, and is shared by later proofs
when they need the same lemma. When a new constant is neither a definition nor a theorem, the
environment stays as the tactic left it. -/
def keepNewConstantsPrivate (before : Environment) (value : Expr) : MetaM Expr := do
  let some (_, order) := newConstants (before.setExporting false) ((← getEnv).setExporting false)
      value
    | return value
  setEnv before
  let rename (copies : NameMap Name) (e : Expr) : Expr := e.replace fun
    | .const n us => (copies.find? n).map (mkConst · us)
    | _ => none
  let mut copies : NameMap Name := {}
  for info in order do
    let base := mkPrivateName before (privateToUserName info.name ++ `_mp)
    let type := rename copies info.type
    let value := rename copies (info.value? (allowOpaque := true)).get!
    -- a copy made for an earlier proof is shared when it is the same, and otherwise numbered
    let mut k := 1
    repeat
      let copy := if k == 1 then base else base.appendIndexAfter k
      match (← getEnv).setExporting false |>.find? copy with
      | some old =>
        if old.type == type && old.value? (allowOpaque := true) == some value then
          copies := copies.insert info.name copy
          break
        k := k + 1
      | none =>
        addDecl <| match info with
          | .defnInfo d => .defnDecl { d with name := copy, type, value }
          | _ => .thmDecl { name := copy, levelParams := info.levelParams, type, value }
        copies := copies.insert info.name copy
        break
  return rename copies value

/-- The statement that `mp` gives the contract theorem `thm` of the function `decl`: `f.spec`
states `specStatement`, and `f.safe`, `f.contract`, `f.denote_eq` and `f.cost_le` state
`f.SafeGoal`, `f.Contract`, `f.DenoteEq` and `f.CostLe`. -/
def contractStatement (decl : FnDecl) (thm : Name) : TermElabM (Option Expr) := do
  let goal (part : Name) : TermElabM (Option Expr) := pure (some (mkConst (decl.name ++ part)))
  match thm with
  | .str _ "spec" =>
    let ty ← elabType (← specStatement decl)
    synthesizeSyntheticMVarsNoPostponing
    return some (← instantiateMVars ty)
  | .str _ "pre_of_isSome" =>
    let ty ← elabType (← preOfSomeStatement decl)
    synthesizeSyntheticMVarsNoPostponing
    return some (← instantiateMVars ty)
  | .str _ "safe" => goal `SafeGoal
  | .str _ "contract" => goal `Contract
  | .str _ "denote_eq" => goal `DenoteEq
  | .str _ "cost_le" => goal `CostLe
  | _ => return none

/-- Whether the constant `c` is a contract theorem as `mp def` or `mp prove` made it: recorded as
one, and stating what `mp` states of its function. -/
def isMpContract (c : Name) : TermElabM Bool := do
  let env := (← getEnv).setExporting false
  let some fn := contractFn? env c | return false
  let (some decl, some info) := (findFn? env fn, env.find? c) | return false
  let some stmt ← (try contractStatement decl c catch _ => pure none) | return false
  isDefEq info.type stmt

/-- The constants that stand for a function other than `owner` or for a statement about its body,
each with its function: its normal form, the definitions that hold the bodies of a function of
this module, and its `Agrees`, `DenoteEq`, `SafeGoal`, `Contract` and `CostLe`. -/
def fnConstants (env : Environment) (owner : Name) : NameMap Name := Id.run do
  let mut fns : NameMap Name := {}
  for (name, _) in (declExt.getState env).toList do
    if name != owner then
      for part in [Name.anonymous, `Agrees, `DenoteEq, `SafeGoal, `Contract, `CostLe] do
        fns := fns.insert (name ++ part) name
  for fn in moduleFns env do
    if fn.name != owner then
      for c in bodyConsts env fn.toFnDecl do fns := fns.insert c fn.name
  return fns

/-- The constants that `e` uses, with the structure of each projection, which `foldConsts`
visits as it visits a constant. -/
def usedConstants (e : Expr) : Array Name := e.getUsedConstants

/-- What `mentionedFn` knows: the function each constant looked through mentions, if any, and the
constants it is still looking through, each with its depth. -/
structure Mentions where
  /-- the function each constant looked through mentions, if any -/
  known : NameMap (Option Name) := {}
  /-- the constants being looked through, by depth -/
  open_ : NameMap Nat := {}

/-- The function among `fns` that `e` mentions, looking through the types and the visible values
of the definitions it uses and through the constructors of the inductive types and structures it
uses, whose fields may state a fact about a function, with the least depth of a constant still
being looked through that `e` reaches, or `depth` when it reaches none. A constant reached again
while it is looked through, as an inductive type is from its constructors, mentions what its
first visit finds; a constant whose search reached one opened before it is not recorded as
mentioning nothing, since that search is not finished, so what is known of a constant does not
depend on the order the constants are looked through. -/
partial def mentionedFn (env : Environment) (fns : NameMap Name) (e : Expr) (depth : Nat := 0) :
    StateM Mentions (Option Name × Nat) := do
  let mut low := depth
  for c in usedConstants e do
    if let some fn := fns.find? c then return (some fn, low)
    if isLeanConst env c then continue
    if let some known := (← get).known.find? c then
      if known.isSome then return (known, low)
      continue
    if let some d := (← get).open_.find? c then
      low := min low d
      continue
    modify fun m => { m with open_ := m.open_.insert c depth }
    let look (e : Expr) := mentionedFn env fns e (depth + 1)
    let (found, reached) ← match env.find? c with
      | some (.defnInfo d) => do
        let (t, l) ← look d.type
        if t.isSome then pure (t, l) else
          let (v, l') ← look d.value
          pure (v, min l l')
      | some (.inductInfo i) => do
        let (t, l) ← look i.type
        if t.isSome then pure (t, l) else
          i.ctors.foldlM (init := (none, l)) fun (acc, l) k => do
            if acc.isSome then return (acc, l)
            let (r, l') ← look (mkConst k)
            return (r, min l l')
      | some (.ctorInfo k) => look k.type
      | _ => pure (none, depth + 1)
    modify fun m => { m with open_ := m.open_.erase c }
    if found.isSome || reached ≥ depth then
      modify fun m => { m with known := m.known.insert c found }
    else low := min low reached
    if found.isSome then return (found, low)
  return (none, low)

/-- What `checkSealed` has found of the imported constants in the file being elaborated, which
holds for every later proof of the file: an imported constant names nothing of the file, so what
it mentions does not depend on the function a proof is of. Both parts depend on the imported
Millipede functions, those that `mentionedFn` looks for, which are fixed for the file, and they
are kept with the hash of those functions' constants, `key`, and dropped when it differs. The
state belongs to the environment and is never exported, so it lasts as long as the file's
elaboration and goes back with the environment when a command fails. -/
structure SealedCache where
  /-- the hash of the imported Millipede functions' constants that both parts depend on -/
  key : UInt64 := 0
  /-- the imported constants found to mention no function -/
  mentionsNone : NameSet := {}
  /-- the imported constants a successful check passed, with the constants they use: neither
  their statements nor their visible values mention a function -/
  passed : NameSet := {}
  deriving Inhabited

initialize sealedCacheExt : EnvExtension SealedCache ← registerEnvExtension (pure {})

/-- Whether the statement `type` holds by definition in `sealedEnv`, where the bodies of the other
functions are opaque, as the equation lemma of a definition does: it is `∀ xs, a = b` with sides
that the kernel finds equal. Such a statement tells nothing of a body. -/
def holdsByDefinition (sealedEnv : Environment) (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ body => do
    let some (_, a, b) := body.eq? | return false
    return Kernel.isDefEqGuarded sealedEnv (← getLCtx) a b

/-- Check a proof of a theorem of the function `owner`, with the bodies of the current module's
other functions sealed: each constant that holds one becomes an opaque constant, which the kernel
never unfolds. The proof is checked again in the kernel, and so is each constant of the module
that it uses, through the constants that they use in turn.

Every constant used, of this module or imported, whose statement mentions another Millipede
function, directly, through a definition, or through the fields of an inductive type or structure
that it uses or projects from, is refused unless it is one of that function's contract theorems
as `mp def` or `mp prove` made them, or a statement that holds by definition with the bodies
sealed. A theorem proved any other way may rest on the function's body, which its own module
and a module that imports it with `import all` see. Return why the proof is refused, if it is. -/
def checkSealed (owner : Name) (type value : Expr) : TermElabM (Option MessageData) := do
  let env := (← getEnv).setExporting false
  let others := (moduleFns env).filter (·.name != owner) |>.map (·.toFnDecl)
  let sealedNames := others.flatMap (bodyConsts env)
  -- a proof names another function's normal form, as its contract does, but nothing else of it
  let hidden := others.flatMap fun fn => (bodyConsts env fn).filter (· != fn.name)
  let fns := fnConstants env owner
  let mut kenv := env.toKernelEnv
  for n in sealedNames do
    if let some (.defnInfo d) := env.find? n then
      if let .ok k := Kernel.Environment.addDeclWithoutChecking kenv
          (.opaqueDecl { d with isUnsafe := false, all := [n] }) then
        kenv := k
  let sealedEnv := Environment.ofKernelEnv kenv
  let checks (type value : Expr) : Bool := match Kernel.check sealedEnv {} value with
    | .ok ty => Kernel.isDefEqGuarded sealedEnv {} ty type
    | .error _ => false
  let refusal := "which a proof sees only through its declaration and contract"
  unless checks type value do
    return some m!"the proof unfolds the body of another function of this module, {refusal}"
  -- what earlier proofs of the file found of imported constants, which are neither of the file
  -- nor private; an exemption of an `Agrees` or a `coreSpec` is never kept
  let cacheable (c : Name) := (env.getModuleIdxFor? c).isSome && !isPrivateName c
  let key := hash (fns.toList.filter fun (c, _) => cacheable c)
  let cache := sealedCacheExt.getState env
  let cache := if cache.key == key then cache else { key }
  let mut known : Mentions :=
    { known := cache.mentionsNone.foldl (init := {}) fun m c => m.insert c none }
  let mut passed : Array Name := #[]
  -- the constants to look at, in the order they are found, from `next` on
  let mut todo := usedConstants type ++ usedConstants value
  let mut next := 0
  let mut seen : NameSet := {}
  while h : next < todo.size do
    let c := todo[next]
    next := next + 1
    if seen.contains c || isLeanConst env c || cache.passed.contains c then continue
    seen := seen.insert c
    if hidden.contains c then
      return some m!"the proof names `{privateToUserName c}`, the body of another function of \
        this module, {refusal}"
    if ← isMpContract c then continue
    let some info := env.find? c | continue
    -- an inductive type or structure states what its constructors' fields state
    let stmt := if info matches .inductInfo _ then Lean.mkConst c else info.type
    let ((fn?, _), known') := (mentionedFn env fns stmt).run known
    known := known'
    if let some fn := fn? then
      unless ← holdsByDefinition sealedEnv info.type do
        return some m!"the proof uses `{privateToUserName c}`, a statement about `{fn}` that is \
          not one of its contract theorems as `mp def` and `mp prove` made them, {refusal}"
    if sealedNames.contains c then continue
    if (env.getModuleIdxFor? c).isSome then
      -- `g.Agrees`, which `mp def g` makes in `g`'s own module, says what it means for a meaning
      -- to agree with `g`; its value names `g` but nothing of its body, and every caller's
      -- `denote_eq` takes it, from an import as from its own module (DECISIONS 17); likewise
      -- `g.coreSpec`, `g`'s contract over Core values, whose postcondition names `g` to say that
      -- a call gives the normal form's result, and which every caller's `safe` reads
      let partOf? : Option Name :=
        if c.isStr && ["Agrees", "coreSpec"].contains c.getString! then some c.getPrefix
        else none
      if let some fn := partOf? then
        -- only the `Agrees` or `coreSpec` that `mp def` made and recorded in `fn`'s own module,
        -- with the type it gives it; the record's import already requires `fn`'s module to have
        -- made it
        let recorded := contractFn? env c == some fn && (findFn? env fn).isSome &&
          env.getModuleIdxFor? c == env.getModuleIdxFor? (fn ++ `sig)
        -- after the parameters of a generic function, as `genericBinders` binds them
        let generic := ((findFn? env fn).map (genericBinderNames ·)).getD #[]
        let peeled := (List.range generic.size).foldl (init := info.type) fun e _ =>
          match e with
          | .forallE _ _ body _ => body
          | e => e
        let shaped := match c.getString!, peeled with
          | "Agrees", .forallE _ (.const ``Millipede.Core.FnMeaning []) (.sort .zero) _ => true
          | "coreSpec", .const ``Millipede.Core.Spec [] => true
          | _, _ => false
        if recorded && shaped then continue
      -- any other imported definition is judged by its visible value too, which may carry a claim
      -- about a function and its proof even when its type names none
      if let some v := info.value? (allowOpaque := true) then
        let ((fn?, _), known') := (mentionedFn env fns v).run known
        known := known'
        if let some fn := fn? then
          return some m!"the proof uses `{privateToUserName c}`, whose value is a statement about \
            `{fn}` that is not one of its contract theorems as `mp def` and `mp prove` made them, \
            {refusal}"
        todo := todo ++ usedConstants v
      if cacheable c then passed := passed.push c
      continue
    let some v := info.value? (allowOpaque := true) | continue
    let levels := info.levelParams.map fun _ => Level.zero
    let t := info.type.instantiateLevelParams info.levelParams levels
    let v := v.instantiateLevelParams info.levelParams levels
    unless checks t v do
      return some m!"the proof uses `{privateToUserName c}`, which unfolds the body of another \
        function of this module, {refusal}"
    todo := todo ++ usedConstants t ++ usedConstants v
  -- every constant the check went through passed, so the imported ones pass for later proofs
  let mentionsNone := known.known.foldl (init := cache.mentionsNone) fun s c fn? =>
    if fn?.isNone && cacheable c then s.insert c else s
  modifyEnv (sealedCacheExt.setState · { cache with
    mentionsNone, passed := passed.foldl (·.insert ·) cache.passed })
  return none

/-- Add the theorem `name` of type `ty` with the proof `value`, which `checkSealed` checks, and
record it as a contract theorem of its function. Constants that the proof made since `env` stay
private. On refusal, return why and restore `env`. -/
def addProof (name : Name) (ty value : Expr) (env : Environment) : TermElabM (Option MessageData) := do
  let value ← keepNewConstantsPrivate env value
  if let some why ← checkSealed name.getPrefix ty value then
    setEnv env
    return some m!"`{name}` is refused: {why}"
  addDecl <| .thmDecl { name, levelParams := [], type := ty, value := ← withStandardAxioms value }
  enableRealizationsForConst name
  modifyEnv (recordContract · name name.getPrefix)
  return none

/-- `set_option mp.typedTerms false` makes `mp def` prove `f.denote_eq` by `mp_eval` even of a body
that a typed term covers, to compare the two. -/
register_option mp.typedTerms : Bool := {
  defValue := true
  descr := "whether `mp def` proves `f.denote_eq` from a typed term where one covers the body"
}

/-- `set_option mp.proofHeartbeats n` bounds each proof that `mp def` and `mp prove` attempt to
`n` thousand heartbeats; a proof that runs out leaves its theorem unproved. -/
register_option mp.proofHeartbeats : Nat := {
  defValue := 400000
  descr := "the heartbeats, in thousands, of each proof that `mp def` attempts"
}

/-- Run a tactic on a statement and add the theorem `name` of the function `f` when it proves it,
where `name` is `f.spec`, `f.safe` or another theorem of `f`. The tactic proves `goal?` when it is
given, a statement that equals `stmt` by unfolding `f`. On failure, return the errors or the goals
left as a message and add nothing. The lemmas that the tactic realizes stay private to the module
either way, and the proof is refused when it relies on the body of another function of the
module. -/
def tryProve (name : Name) (stmt : Term) (tac : TSyntax `tactic) (goal? : Option Term := none) :
    CommandElabM (Option MessageData) := withStdWP <| liftTermElabM <| withCurrHeartbeats <|
    -- the tactic's own bound is below, and what follows it, such as the checks of the proof, has
    -- as much again
    withTheReader Core.Context (fun c =>
      { c with maxHeartbeats := 2 * mp.proofHeartbeats.get c.options * 1000 }) do
  let elabStmt (t : Term) : TermElabM Expr := do
    let ty ← elabType t
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty
  if (← getEnv).contains name then
    return some m!"`{name}` is refused: a declaration that `mp` did not make has its name, which \
      is reserved for a contract theorem of `{name.getPrefix}`"
  let ty ← elabStmt stmt
  let goal ← mkFreshExprMVar (← match goal? with | some g => elabStmt g | none => pure ty)
  let env ← getEnv
  let before ← Core.getMessageLog
  Core.resetMessageLog
  -- each attempt has its own bound on heartbeats, and running out of them leaves the theorem
  -- unproved rather than failing the command
  let budget := mp.proofHeartbeats.get (← getOptions)
  let attempt := withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
      Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  let result ← tryCatchRuntimeEx (Except.ok <$> attempt) fun ex =>
    pure (Except.error ex.toMessageData)
  let remaining ← match result with
    | .ok remaining => pure remaining
    | .error msg =>
      Core.setMessageLog before
      setEnv env
      return some m!"`{name}` is not proved: {msg}"
  let remaining ← remaining.filterM fun g => return !(← g.isAssigned)
  let logged ← Core.getMessageLog
  Core.setMessageLog before
  let value ← instantiateMVars goal
  let failure? ← if logged.hasErrors then
      let errs := logged.toList.filter (·.severity == .error) |>.map (·.data)
      pure (some m!"`{name}` is not proved:\n{MessageData.joinSep errs "\n"}")
    else if !remaining.isEmpty then
      let goals ← remaining.mapM fun g => do pure m!"{← Meta.ppGoal g}"
      pure (some m!"`{name}` is not proved; goals left:\n{MessageData.joinSep goals "\n\n"}")
    else if value.hasSyntheticSorry || value.hasMVar then
      pure (some m!"`{name}` is not proved")
    else pure none
  if let some msg := failure? then
    setEnv env
    return some msg
  addProof name ty value env

/-- Whether `mp def` or `mp prove` has made the contract theorem `name`. A theorem of the same name
made any other way does not count. -/
def hasTheorem (name : Name) : CommandElabM Bool := return (contractFn? (← getEnv) name).isSome

/-- The tactic step that proves `hyp : g.Agrees (setting.env "g")` for a callee `g` of `f` in the
proof of `f.safe` or `f.contract`, from the hypothesis that the environment meets `g`'s spec,
`g.coreSpec`. Where the normal form `g` gives a result, `g.pre_of_isSome` says that `g`'s
precondition held, so the spec says that the environment's meaning gives a result, which
`g.coreSpec`'s postcondition says is the normal form's. The spec applies to arguments that fit
`g`'s Core types, and a size among them fits because `g`'s precondition or the invariant of a value
that holds it bounds it. Nothing of `g`'s body is read. For a call of an instance of a generic `g`,
the agreement and the spec are `g`'s at the instance's arguments, under the instance's symbol. -/
def calleeAgreement (info callee : FnDecl) (call? : Option InstanceCall) (hyp : Ident) :
    CommandElabM (TSyntax `tactic) := do
  let ys := (Array.range callee.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
  let named ← liftTermElabM <| match call? with
    | some call => instanceNamedArgs callee call
    | none => pure #[]
  let sym := match call? with
    | some call => call.request.symbol
    | none => callee.sym
  let agrees := appNamed (mkCIdent (callee.name ++ `Agrees)) named
  let coreSpecId := mkCIdent (callee.name ++ `coreSpec)
  let coreSpec := appNamed coreSpecId named
  let inst ← liftTermElabM <| Denote.simpArgs Denote.instLemmas
  let specs := mkCIdent (info.name ++ `specs)
  let calleePre := mkCIdent (callee.name ++ `Pre)
  let preOfSome ← appIdents (mkCIdent (callee.name ++ `pre_of_isSome)) ys
  let held ← (ys.map (fun y => (⟨y.raw⟩ : Term))).foldrM (fun y acc => `(⟨$y, $acc⟩))
    (← `(⟨rfl, $preOfSome __mp_some⟩))
  -- an argument of an enum type is admitted constructor by constructor
  let admits ← (ys.zip callee.params.toArray).foldlM (init := ← `(tactic|
      (simp [$coreSpecId:ident, $(mkCIdent (callee.name ++ `sig)):ident,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.TyList.admitsAll,
        Millipede.Core.TyList.admitsAt, Millipede.Core.Scalar.size, List.length_map,
        Vector.length_toList, List.all_map, List.all_eq_true, Millipede.toNat_lt_u64,
        Millipede.toNat_lt_u8, Millipede.Data.ty, $inst,*]
        <;> grind [Millipede.Eval.lt_pow_bits, $calleePre:ident])))
    fun acc (y, (_, ty)) => match ty with
      | .enum .. | .result .. => `(tactic| (cases $y:ident <;> $acc))
      | _ => pure acc
  let agree ← if callee.hasEnsures then `(__mp_ens.1) else `(__mp_ens)
  let agree ← if ys.isEmpty then `($agree rfl __mp_res __mp_hres)
    else `($agree $ys* rfl __mp_res __mp_hres)
  `(tactic| have $hyp:ident : $agrees (setting.env $(quote sym)) := by
      intro $ys* __mp_w __mp_some
      obtain ⟨__mp_res, __mp_hres⟩ := Option.isSome_iff_exists.mp __mp_some
      obtain ⟨__mp_r, __mp_hr, -, __mp_ens⟩ := setting.meets $(quote sym) $coreSpec
        (by simp [$specs:ident]) [$vals,*] __mp_w
        (by have := $preOfSome __mp_some
            $admits:tactic)
        (by dsimp only [$coreSpecId:ident]; exact $held)
      dsimp only [$coreSpecId:ident] at __mp_ens
      rw [__mp_hr, __mp_hres, Option.map_some]
      exact congrArg some $agree)

/-- What a proof by `bridgeTactic` proves: `f.safe` from the normal form's specification `f.spec`,
`f.safe` from a triple that says only that the normal form gives a result, proved by the tactic
given, or `f.contract`. -/
inductive BridgeGoal where
  /-- `f.safe` from `f.spec` -/
  | safeBySpec
  /-- `f.safe` from a triple without a postcondition, proved by the tactic -/
  | safeByTriple (tac : TSyntax `tactic)
  /-- `f.contract` -/
  | contract

/-- The tactic that proves `f.safe` or `f.contract` of a function with a normal form from the
normal form's specification and `f.denote_eq`. The precondition gives the arguments as encodings
of Lean values, the specification gives the normal form's result, and `f.denote_eq`, applied to the
callees' agreements that `calleeAgreement` proves from their specs, says that the Core meaning
gives the same. The postcondition of `f.contract` says that the result is the normal form's,
which `f.denote_eq` gives for all arguments with a result, and, when the function has an
`ensures` clause, that it meets the clause, which `f.spec` gives. -/
def bridgeTactic (info : FnDecl) (callees : List (FnDecl × Option InstanceCall))
    (goal : BridgeGoal) : CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let f := mkCIdent info.name
  let denote := mkCIdent (info.name ++ `denote_eq)
  let hyps := (Array.range callees.length).map fun k => mkIdent (.mkSimple s!"__mp_callee{k}")
  let contract := goal matches .contract
  let mut tacs : Array (TSyntax `tactic) := #[]
  let stmt := mkCIdent (info.name ++ if contract then `Contract else `SafeGoal)
  -- a generic function's parameters and what they fit come first, and pass on to `f.denote_eq`
  let generic := genericBinderNames info ++ genericHypNames info
  tacs := tacs.push (← `(tactic| unfold $stmt:ident))
  tacs := tacs.push (← if contract then `(tactic| intro $generic* width setting res hres)
    else `(tactic| intro $generic* width setting))
  -- peel the arguments off the precondition, one existential at a time
  tacs := tacs.push (← `(tactic| have hreq := setting.«requires»))
  for x in xs do
    tacs := tacs.push (← `(tactic| obtain ⟨$x:ident, hreq⟩ := hreq))
  tacs := tacs.push (← `(tactic| obtain ⟨hargs, hpre⟩ := hreq))
  -- the callees' meanings agree with their normal forms where their contracts apply
  for ((callee, call?), hyp) in callees.zip hyps.toList do
    tacs := tacs.push (← calleeAgreement info callee call? hyp)
  -- the meaning of `f.core` at arguments where the normal form gives `r`
  let meaningAt (ys : Array Ident) (r : Term) : CommandElabM (TSyntax `tactic) := do
    `(tactic| have hm := @$denote $generic* width setting.env setting.oracle $hyps* $ys*
        setting.world (by simp only [$r:term, Option.isSome_some]))
  match goal with
  | .contract =>
    let ys := (Array.range xs.size).map fun k => mkIdent (.mkSimple s!"__mp_x{k}")
    let agree ← `(tactic| (
      intro $ys* hy res' hres'
      $(← meaningAt ys (← `(hres'))):tactic
      rw [hres', Option.map_some] at hm
      simp only [Millipede.Core.Fn.Setting.ctx, hy, hm, Option.some.injEq] at hres
      exact hres.symm))
    if info.hasEnsures then
      let spec ← appIdents (mkCIdent (info.name ++ `spec)) xs
      let witnesses ← (xs.map (fun x => (⟨x.raw⟩ : Term)) ++ #[← `(hargs)]).foldrM
        (fun w acc => `(⟨$w, $acc⟩)) (← `(⟨r, hres.symm, hpost⟩))
      let meetsPost ← `(tactic| (
        obtain ⟨r, hr, hpost⟩ := Millipede.Triple.option_some $spec hpre
        $(← meaningAt xs (← `(hr))):tactic
        rw [hr, Option.map_some] at hm
        simp only [Millipede.Core.Fn.Setting.ctx, hargs, hm, Option.some.injEq] at hres
        exact $witnesses))
      -- each block closes the first goal left
      tacs := tacs.push (← `(tactic| refine ⟨?_, ?_⟩))
      tacs := tacs.push agree
      tacs := tacs.push meetsPost
    else
      tacs := tacs.push agree
  | .safeBySpec | .safeByTriple _ =>
    let triple ← match goal with
      | .safeByTriple tac =>
        let pre ← appIdents (mkCIdent (info.name ++ `Pre)) xs
        `((show Std.WP.Triple $(← appIdents f xs) $pre (fun _ => True) Lean.Order.bot by
            simp only [$f:ident]; $tac:tactic))
      | _ => appIdents (mkCIdent (info.name ++ `spec)) xs
    tacs := tacs.push (← `(tactic|
      obtain ⟨r, hr, -⟩ := Millipede.Triple.option_some $triple hpre))
    tacs := tacs.push (← meaningAt xs (← `(hr)))
    tacs := tacs.push (← `(tactic| rw [hr, Option.map_some] at hm))
    tacs := tacs.push (← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx, hargs]))
    tacs := tacs.push (← `(tactic| rw [hm]))
    tacs := tacs.push (← `(tactic| simp))
  `(tactic| ($tacs;*))

/-- The tactic that proves `f.contract` of an effectful function from `f.spec` and `f.denote_eq`.
The postcondition of `Effect.spec` is about every tuple of Lean arguments whose encodings are the
arguments; for each, `f.spec` gives the normal form's result, which meets the postcondition with
the events it appends, and `f.denote_eq`, applied to the agreements of the callees that call no
extern, says that the Core meaning gives back its encoding. -/
def effectContractTactic (info : FnDecl) (callees : List (FnDecl × Option InstanceCall)) :
    CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let hyps := (Array.range callees.length).map fun k => mkIdent (.mkSimple s!"__mp_callee{k}")
  let stmt := mkCIdent (info.name ++ `Contract)
  let coreSpec := mkCIdent (info.name ++ `coreSpec)
  let spec := mkCIdent (info.name ++ `spec)
  let denote := mkCIdent (info.name ++ `denote_eq)
  let mut tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| unfold $stmt:ident),
    ← `(tactic| intro width setting res hres),
    -- the tuple of arguments, taken apart into the parameters
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, Prod.forall]),
    ← if xs.isEmpty then `(tactic| intro _ hargs hpre) else `(tactic| intro $xs* hargs hpre)]
  for ((callee, call?), hyp) in callees.zip hyps.toList do
    tacs := tacs.push (← calleeAgreement info callee call? hyp)
  let k := info.finals.length
  let r := mkIdent `__mp_nf
  let parts ← liftTermElabM (tupleParts r (k + 1))
  let outs := parts.pop
  let b ← if k == 0 then pure outs[0]! else `(($(outs[0]!), $(outs[1:].toArray),*))
  tacs := tacs ++ #[
    ← `(tactic| have hadm := setting.admits),
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, hargs] at hadm),
    ← `(tactic| obtain ⟨$r:ident, hr, events, hev, hpost⟩ := Millipede.Triple.option_some
      ($spec setting.ctx setting.meets setting.world $xs* hadm) hpre),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx] at hr hpost),
    ← `(tactic| have hm := @$denote width setting.env setting.oracle $hyps* $xs* setting.world
      (by simp only [hr, Option.isSome_some])),
    ← `(tactic| rw [hr, Option.map_some] at hm),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx, hargs, hm, Option.some.injEq] at hres),
    ← `(tactic| subst hres),
    ← `(tactic| exact ⟨$b, events, rfl, hev, hpost⟩)]
  `(tactic| ($tacs;*))

/-- The tactic that proves `f.safe` of an effectful function from `f.spec` and `f.denote_eq`: the
precondition of `Effect.spec` gives Lean arguments that meet `f.Pre`, `f.spec` says that the normal
form gives a result on them, and `f.denote_eq` that the Core meaning gives its encoding. -/
def effectSafeTactic (info : FnDecl) (callees : List (FnDecl × Option InstanceCall)) :
    CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let hyps := (Array.range callees.length).map fun k => mkIdent (.mkSimple s!"__mp_callee{k}")
  let coreSpec := mkCIdent (info.name ++ `coreSpec)
  let spec := mkCIdent (info.name ++ `spec)
  let denote := mkCIdent (info.name ++ `denote_eq)
  let r := mkIdent `__mp_nf
  let mut tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| unfold $(mkCIdent (info.name ++ `SafeGoal)):ident),
    ← `(tactic| intro width setting),
    ← `(tactic| have hreq := setting.«requires»),
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, Prod.exists] at hreq)]
  -- the arguments, one existential at a time
  for x in (if xs.isEmpty then #[mkIdent `__mp_unit] else xs) do
    tacs := tacs.push (← `(tactic| obtain ⟨$x:ident, hreq⟩ := hreq))
  tacs := tacs.push (← `(tactic| obtain ⟨hargs, hpre⟩ := hreq))
  for ((callee, call?), hyp) in callees.zip hyps.toList do
    tacs := tacs.push (← calleeAgreement info callee call? hyp)
  tacs := tacs ++ #[
    ← `(tactic| have hadm := setting.admits),
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, hargs] at hadm),
    ← `(tactic| obtain ⟨$r:ident, hr, -⟩ := Millipede.Triple.option_some
      ($spec setting.ctx setting.meets setting.world $xs* hadm) hpre),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx] at hr),
    ← `(tactic| have hm := @$denote width setting.env setting.oracle $hyps* $xs* setting.world
      (by simp only [hr, Option.isSome_some])),
    ← `(tactic| rw [hr, Option.map_some] at hm),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx, hargs]),
    ← `(tactic| rw [hm]),
    ← `(tactic| simp)]
  `(tactic| ($tacs;*))

/-- The first steps of the proof of `f.DenoteEq`: unfold the statement, introduce the arguments
and the callees' agreements, take the normal form's result `r` as `h : f xs = some r`, and unfold
the bodies of `f` in `h` and of `f.core` in the goal. The test of the precondition that the normal
form of a function with a `requires` clause starts with, when `guarded`, becomes a hypothesis. A
generic function's parameters and what they fit come first, and its Core term is instantiated at
them. -/
def denoteSetup (info : LocalFn) (guarded : Bool) : CoreM (TSyntax `tactic) := do
  let simpLemmas (names : Array Name) : CoreM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
    names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let env ← getEnv
  let callees := pureCallees env info.callees
  let unfold ← simpLemmas (#[info.name ++ `DenoteEq, info.name ++ `Agrees] ++
    (callees.map (· ++ `Agrees)).toArray)
  let nf ← simpLemmas #[info.name, hiddenName env info.name]
  let core ← simpLemmas #[coreName env info.name, hiddenName env (coreName env info.name)]
  -- one agreement for each callee that is not generic and for each instance called
  let agreements := callees.foldl (init := 0) fun count c =>
    count + match findFn? env c with
      | some decl => if decl.generic.isEmpty then 1
        else (info.instanceCalls.filter (·.fn == c)).length
      | none => 1
  let hyps := (List.range agreements).toArray.map fun k =>
    mkIdent (Name.appendIndexAfter `hcallee k)
  let generic := genericBinderNames info.toFnDecl ++ genericHypNames info.toFnDecl
  let xs := info.paramIdents
  let inst ← simpLemmas Denote.instLemmas
  let instantiate ← `(tactic| simp only [$inst,*])
  let guard ← if guarded then
      pure #[← `(tactic| simp only [Millipede.ite_throw_eq_some] at h),
        ← `(tactic| obtain ⟨_, h⟩ := h)]
    else pure #[]
  let tacs : Array (TSyntax `tactic) :=
    #[← `(tactic| simp only [$unfold,*]),
      ← `(tactic| intro $generic* width env oracle $hyps* $xs* world hsome),
      ← `(tactic| obtain ⟨r, h⟩ := Option.isSome_iff_exists.mp hsome),
      ← `(tactic| rw [h, Option.map_some]),
      ← `(tactic| simp only [$nf,*] at h)] ++ guard ++
    #[← `(tactic| simp only [$core,*])] ++
    (if info.generic.isEmpty then #[] else #[instantiate])
  `(tactic| ($tacs;*))

/-- The tactic that proves `f.DenoteEq` by evaluating the Core term symbolically next to the normal
form, with `mp_eval`, after splitting each parameter of an enum type into its constructors. -/
def denoteTactic (info : LocalFn) (guarded : Bool := false) : CoreM (TSyntax `tactic) := do
  let splits ← (info.params.toArray.zip info.paramIdents).filterMapM fun ((_, ty), x) => do
    match ty with
    | .enum .. | .result .. | .ref _ (.enum ..) | .ref _ (.result ..) =>
      return some (← `(tactic| cases $x:ident))
    | _ => return none
  let tacs := #[← denoteSetup info guarded] ++ splits ++ #[← `(tactic| all_goals mp_eval)]
  `(tactic| ($tacs;*))

/-- Prove `f.pre_of_isSome` of a function with a normal form: by the test the normal form starts
with when the function has a `requires` clause, and trivially otherwise. -/
def provePreOfSome (info : LocalFn) : CommandElabM Unit := do
  let name := info.name ++ `pre_of_isSome
  if info.effectful || (← hasTheorem name) then return
  -- a generic function's parameters come first
  let xs := info.generic.toArray.map (mkIdent ·.1) ++ info.paramIdents
  let nf ← liftTermElabM <| Denote.simpArgs #[info.name, hiddenName (← getEnv) info.name]
  let tac ← if info.hasRequires then
      `(tactic| (intro $xs* h; simp only [$nf,*] at h; split at h <;> first | assumption | simp [Millipede.isSome_throw] at h))
    else `(tactic| (intro $xs* _; trivial))
  if let some msg ← tryProve name (← liftTermElabM (preOfSomeStatement info.toFnDecl)) tac then
    logError msg

/-- Prove what `mp def` can of a function once its normal-form specification `f.spec` is proved
or given up on: `f.denote_eq`, then `f.safe` by the interval analysis, from `f.spec` and
`f.denote_eq`, from `f.denote_eq` and a triple that `triple?` proves, which says only that the
normal form gives a result, or, for an effectful function without both theorems, by `mp_safe`'s
evaluation of the Core term, then `f.contract`. Returns the messages of what is left. -/
def proveCore (info : LocalFn) (callees : List Name) (triple? : Option (TSyntax `tactic) := none) :
    CommandElabM (List MessageData) := do
  let mut left := []
  let denoteName := info.name ++ `denote_eq
  if !info.hasNormalForm then
    pure ()
  else if !(← hasTheorem denoteName) then
    -- the symbolic evaluation proves every function with a normal form, so a failure is an error
    if let some msg ← tryProve denoteName (mkCIdent (info.name ++ `DenoteEq))
        (← liftCoreM (denoteTactic info info.hasRequires)) then
      logError msg
  let env ← getEnv
  -- each callee, and each instance of a generic callee, in the order of `f.DenoteEq`'s premises
  let calleeDecls : List (FnDecl × Option InstanceCall) := (pureCallees env callees).flatMap fun c =>
    match findFn? env c with
    | some decl => if decl.generic.isEmpty then [(decl, none)]
      else (info.instanceCalls.filter (·.fn == c)).map fun call => (decl, some call)
    | none => []
  let specProved ← hasTheorem (info.name ++ `spec)
  let denoteProved := info.hasNormalForm && (← hasTheorem denoteName)
  let safeName := info.name ++ `safe
  if !(← hasTheorem safeName) then
    let core := coreIdent env info.name
    let checked ← `((by decide : Millipede.Core.Fn.check $core = true))
    let safeGoal := mkCIdent (info.name ++ `SafeGoal)
    let exactCheck ← `(tactic| exact Millipede.Core.Fn.safe_of_check rfl $checked)
    -- the interval analysis needs the numbers of a Core term, which a generic function's lacks
    let mut tacs := #[← if info.generic.isEmpty then
        `(tactic| (unfold $safeGoal:ident; intro width; $exactCheck:tactic))
      else `(tactic| fail "the interval analysis does not read a generic function")]
    if denoteProved && specProved then
      tacs := tacs.push (← if info.effectful then effectSafeTactic info.toFnDecl calleeDecls
        else bridgeTactic info.toFnDecl calleeDecls .safeBySpec)
    -- an effectful function without a normal form, or whose specification is not proved, is
    -- proved safe by evaluating its term alone
    else if info.effectful && info.generic.isEmpty then
      let hidden := mkCIdent (hiddenName env (coreName env info.name))
      tacs := tacs.push (← `(tactic| mp_safe $safeGoal $(mkCIdent (info.name ++ `coreSpec))
        $(mkCIdent (info.name ++ `sig)) $(mkCIdent (info.name ++ `specs)) $core $hidden))
    -- without an `ensures` clause the triple is `f.spec` itself, whose proof has just failed
    if let (true, some triple) := (denoteProved && !info.effectful && info.hasEnsures, triple?) then
      tacs := tacs.push (← bridgeTactic info.toFnDecl calleeDecls (.safeByTriple triple))
    let tac ← tacs[1:].foldlM (init := tacs[0]!) fun acc t =>
      `(tactic| first | $acc:tactic | $t:tactic)
    if let some msg ← tryProve safeName safeGoal tac then
      left := left ++ [msg]
  let contractName := info.name ++ `contract
  let contractGoal := mkCIdent (info.name ++ `Contract)
  if !(← hasTheorem contractName) then
    if info.effectful && info.hasNormalForm && denoteProved && specProved then
      if let some msg ← tryProve contractName contractGoal
          (← effectContractTactic info.toFnDecl calleeDecls) then
        left := left ++ [msg]
    else if info.effectful && !info.hasNormalForm && !info.hasEnsures then
      if let some msg ← tryProve contractName contractGoal
          (← `(tactic| (unfold $contractGoal:ident; intro _ _ _ _; trivial))) then
        left := left ++ [msg]
    else if denoteProved && !info.effectful && (specProved || !info.hasEnsures) then
      if let some msg ← tryProve contractName contractGoal
          (← bridgeTactic info.toFnDecl calleeDecls .contract) then
        left := left ++ [msg]
    else
      let reason :=
        if !info.hasNormalForm then m!"a function without a normal form has no proof of it yet"
        else if info.effectful && !specProved then m!"`{info.name}.spec` is not proved"
        else if !denoteProved then m!"`{denoteName}` is not proved"
        else m!"`{info.name}.spec` is not proved"
      left := left ++ [m!"`{contractName}` is not proved, because {reason}"]
  let proved := (← hasTheorem safeName) && (← hasTheorem contractName)
  let claims := if info.hasNormalForm then [`spec, `denote_eq, `safe, `contract]
    else [`safe, `contract]
  let openClaims ← claims.filterM fun n => do
    return !(← hasTheorem (info.name ++ n))
  modifyEnv fun env => addLocalFn env { info with proved, openClaims }
  return left

/-- Whether `f.safe` is left unproved while `f.spec` is proved, for a function with a normal form.
`f.safe` follows from `f.spec` and `f.denote_eq`, so this is an error rather than a goal left for
`mp prove`, which proves only the specification. -/
def safeLeftWithSpec (info : LocalFn) : CommandElabM Bool := do
  return !info.effectful && coreStated (← getEnv) info &&
    (← hasTheorem (info.name ++ `spec)) &&
    !(← hasTheorem (info.name ++ `safe))

/-- Prove the specification `f.spec` of the normal form with `tac` and tag it `@[spec]`. -/
def proveSpec (info : FnDecl) (tac : TSyntax `tactic) : CommandElabM (Option MessageData) := do
  let specName := info.name ++ `spec
  let goal ← liftTermElabM (specStatement info (mkCIdent (hiddenName (← getEnv) info.name)))
  if let some msg ← tryProve specName (← liftTermElabM (specStatement info)) tac goal then
    return some msg
  elabGenerated (← `(attribute [spec] $(mkCIdent specName)))
  return none

/-- The statements of a body: the elements of a `do` block, or a term read as a block of
term-level `let`s ending in an expression. -/
partial def bodyElems (body : Term) : TermElabM (List Syntax) := do
  match body with
  | `(do $seq) => return (doElems seq).toList
  | `(let $x:ident : $t := $e; $b) => return (← `(doElem| let $x:ident : $t := $e)) :: (← bodyElems b)
  | `(let $x:ident := $e; $b) => return (← `(doElem| let $x:ident := $e)) :: (← bodyElems b)
  | _ => return [← `(doElem| $body:term)]

/-- The parameters of an `mp def` from its binders, which are explicit and have types. -/
def readParams (binders : Array Syntax) : CheckM (List (Name × MTy)) := do
  let mut out := #[]
  for b in binders do
    unless b.isOfKind ``Lean.Parser.Term.explicitBinder do
      throwErrorAt b "a parameter is written `(x : T)`"
    unless b[2].getNumArgs == 2 do throwErrorAt b "a parameter needs a type"
    for x in b[1].getArgs do
      -- a cursor parameter is its slice and its window
      if let some ps ← cursorParams? x.getId ⟨b[2][1]⟩ checkType then
        out := out ++ ps.toArray
      else
        out := out.push (x.getId, ← checkType ⟨b[2][1]⟩)
  return out.toList

/-- The Lean type of what the normal form gives back: the result, paired with the final values of
the `&mut` parameters when there are any. -/
def FnDecl.nfResult (info : FnDecl) : TermElabM Term := do
  let r ← info.result.lean
  let fs ← info.finals.mapM fun (_, t) => t.lean
  -- an effectful function gives back the world after the call last
  let fs ← if info.effectful then pure (fs ++ [← `(Millipede.World)]) else pure fs
  match fs.reverse with
  | [] => pure r
  | last :: earlier =>
    let tail ← earlier.foldlM (fun acc t => `($t × $acc)) last
    `($r × $tail)

/-- The `CallResult` that the Core meaning gives back for a normal-form result `r` and a world:
the encoded result, the encoded final values of the `&mut` parameters, and the world. -/
def callResultTerm (info : FnDecl) (r world : Term) : TermElabM Term := do
  let k := info.finals.length
  let parts ← tupleParts r (if info.effectful then k + 1 else k)
  let result := parts[0]!
  let finals ← parts[1:k + 1].toArray.mapM fun t => `(Millipede.Data.toVal $t)
  -- the world after the call of an effectful function is the last component
  let world := if info.effectful then parts.back! else world
  `(({ result := Millipede.Data.toVal $result, finals := [$finals,*], world := $world } :
      Millipede.Core.CallResult))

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
    -- the capabilities are checked and erased, and everything after is made without them
    let erased ← eraseCaps name ((ids.toList.zip params).map fun (id, x, ty) => (id, x, ty))
      result body
    let (params, result, body) := (erased.params.map (·.2), erased.result, erased.body)
    let sig : Sig := { params := params.map (·.2.core), result := result.core }
    let fn : Fn :=
      { name := toString name, sig, body := coreOfBody (erased.params.map (·.1)) body, inline }
    let callees := (blockCallees body).eraseDups
    let info : LocalFn :=
      { name, sym := toString name, params, result, sig, proved := false, body := fn, callees,
        hasEnsures, inline, caps := erased.caps }
    return (info, body, erased.params.map (·.1))
  go.run' 0

/-- Define the normal form `f`: the parameters, a mutable copy of each `&mut` parameter, and the
body in `do` notation, after `let`s of the standard axioms. The body is held by a private
definition with a hidden name, which is defined in `f`'s namespace, and `f` is an alias of it.
Both are noncomputable, so that an importer cannot run them either. The equation lemmas of the
body leave the `let`s out, and those of `f` give only the alias.

A function with a `requires` clause, `guarded`, has a normal form that is `none` where its
precondition fails, so that a result of `f` tells a caller that the precondition held, as
`f.pre_of_isSome` states. A precondition that is not decidable is tested classically.

A body that a typed term covers has its normal form given, `typed?`, as the type and value of the
partially evaluated denotation, which is defined as it is. -/
def defineNormalForm (info : FnDecl) (body : List St) (guarded : Bool := false)
    (typed? : Option (Expr × Expr) := none) : CommandElabM Unit := do
  let finals := info.finals.toArray.map fun (x, _) => mkIdent x
  -- an effectful function's world is a mutable variable that it gives back last
  let (finals, effect?) := match info.worldIdents with
    | #[ctx, world] => (finals.push world, some (ctx, world))
    | _ => (finals, none)
  let (binders, result, seq) ← liftTermElabM do
    let copies ← finals.mapM fun x =>
      finalCopy x ((info.finals.find? (mkIdent ·.1 == x)).map (·.2) |>.getD .unit)
    let elems ← nfBlock { finals, tail := true, result := ← info.result.lean, effect? } body
    let binders := (← info.worldBinders) ++ (← paramBinders info.params)
    return (binders, ← info.nfResult, ← mkDoSeq (copies ++ elems))
  let pre := mkCIdent (info.name ++ `Pre)
  let xs := info.paramIdents
  let preXs ← appIdents pre xs
  -- the precondition is unfolded to find its test, which is classical only when no decidable one
  -- is found; unfolding by `delta` leaves no cast in the test, so the kernel evaluates it
  let value ← if guarded then
      `(haveI : Decidable $preXs := by delta $pre:ident; exact inferInstance
        if $preXs then do $seq else throw ())
    else `(do $seq)
  let env ← getEnv
  let hidden := hiddenName env info.name
  if let some (type, value) := typed? then
    liftTermElabM do
      let value ← lambdaTelescope value fun xs b => do mkLambdaFVars xs (← withStandardAxioms b)
      addMpDef hidden type value (compile := false) (unfoldLast := true)
  else withScope (fun s => { s with currNamespace := info.name.getPrefix }) do
    elabGenerated (← `(open scoped Classical in private noncomputable def
      $(mkIdent (hiddenShort env info.name)):ident $binders* : Option $result :=
        let _propext := @propext
        let _choice := @Classical.choice.{1}
        let _sound := @Quot.sound.{1}
        $value)) [hidden]
  elabGenerated (← `(@[no_expose] public noncomputable def $(rootIdent info.name):ident $binders* :
    Option $result := $(mkCIdent hidden) $info.nfArgs*)) [info.name]
  liftTermElabM do
    if typed?.isNone then addEqnLemmas hidden
    addEqnLemmas info.name

/-- The premises of `f.DenoteEq`, in order: the agreement of each callee without effects, and of
each instance called of a generic one, as `calleeStatements` states them. -/
def premisesOf (env : Environment) (info : LocalFn) : List Translate.Premise :=
  (pureCallees env info.callees).flatMap fun c =>
    match findFn? env c with
    | some decl =>
      if decl.generic.isEmpty then [{ fn := c }]
      else (info.instanceCalls.filter (·.fn == c)).map fun call => { fn := c, inst? := some call }
    | none => [{ fn := c }]

/-- The typed term of a function's body and its normal form, when a typed term covers the body:
a function without generic parameters, whose callees are not generic either. `ids` are the unique
ids of the parameters. -/
def typedBody? (info : LocalFn) (ids : List Nat) (body : List St) :
    TermElabM (Option (Translate.Body × Expr × Expr)) := do
  unless mp.typedTerms.get (← getOptions) do return none
  unless info.generic.isEmpty do
    trace[mp.translate] "{info.name}: a typed term does not cover the body of a generic function"
    return none
  let env ← getEnv
  tryCatchRuntimeEx (do
      let pre? := if info.hasRequires then some (info.name ++ `Pre) else none
      let b ← Translate.translate
        { name := info.name, params := ids.zip info.params, result := info.result,
          body := body,
          callees := premisesOf env info, pre? := pre?, fx := info.effectful }
      let (type, value) ← Translate.normalForm b (info.params.map (·.1))
      trace[mp.translate] "{info.name}: the normal form {value}"
      return some (b, type, value))
    fun e => do
      trace[mp.translate] "{info.name}: {e.toMessageData}"
      return none

/-- Prove `f.denote_eq` of a function with a typed body: `Typed.Exp.agrees` at the body, which
`checkSealed` and the kernel check as any other proof. -/
def proveTypedDenote (info : LocalFn) (b : Translate.Body) : CommandElabM Unit := do
  let name := info.name ++ `denote_eq
  let msg? ← liftTermElabM do
    let env ← getEnv
    let some (.defnInfo stmt) := (env.setExporting false).find? (info.name ++ `DenoteEq)
      | throwError "`{info.name ++ `DenoteEq}` is not defined"
    let value ← Translate.denoteProof b (mkConst (coreName env info.name)) stmt.value
    addProof name (mkConst (info.name ++ `DenoteEq)) value env
  if let some msg := msg? then logError msg

/-- The Core contract `f.coreSpec` of an effectful function, `Effect.spec` over the tuple of its
parameters and the tuple of its result and final values: its precondition is `f.Pre`, and its
postcondition is `f.Post` of the world before the call, the events the call appends and the width
of a word. -/
def effectSpecTerm (info : FnDecl) (sig : Term) : TermElabM Term := do
  let p := mkIdent `__mp_p
  let b := mkIdent `__mp_b
  let n := info.params.length
  let tys ← info.params.toArray.mapM (·.2.lean)
  let paramTy ← if tys.isEmpty then `(Unit) else
    tys.pop.foldrM (init := tys.back!) fun t acc => `($t × $acc)
  let xs ← if n == 0 then pure #[] else tupleParts p (n - 1)
  let vals ← xs.mapM fun x => `(Millipede.Data.toVal $x)
  let k := info.finals.length
  let outTys ← (info.result :: info.finals.map (·.2)).toArray.mapM (·.lean)
  let outTy ← outTys.pop.foldrM (init := outTys.back!) fun t acc => `($t × $acc)
  let outs ← tupleParts b k
  let finals ← outs[1:].toArray.mapM fun t => `(Millipede.Data.toVal $t)
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  `(Millipede.Effect.spec $sig (fun ($p : $paramTy) => [$vals,*]) (fun ($p : $paramTy) => $pre $xs*)
      (fun ($b : $outTy) => (Millipede.Data.toVal $(outs[0]!), [$finals,*]))
      (fun width ($p : $paramTy) ($b : $outTy) trace events => $post $xs* $outs* trace events width))

/-- Define `f.coreSpec`, `f.specs`, `f.SafeGoal` and `f.Contract`, the statements of the
function's obligations and contract in the shapes of `Core.Fn.Safe` and `Core.Fn.Satisfies`.
The precondition holds of arguments that encode Lean values meeting `f.Pre`, and the
postcondition says that what the call gives back encodes a normal-form result meeting
`f.Post`. A function without `ensures` promises nothing. The statements of a generic function
are about its instance at every value of its parameters, as `forallGeneric` binds them, and its
`coreSpec` takes them as arguments. A call of an instance is read with the callee's spec at the
instance's arguments. -/
def defineCoreStatements (info : LocalFn) : CommandElabM Unit := do
  let name := info.name
  let xs := info.paramIdents
  let pre := mkCIdent (name ++ `Pre)
  let post := mkCIdent (name ++ `Post)
  let (gBinders, core, sig) ← liftTermElabM do
    let core ← statedCore info.toFnDecl (coreIdent (← getEnv) name)
    let sig : Term ← if info.generic.isEmpty then pure (mkCIdent (name ++ `sig))
      else `(Millipede.Core.Sig.inst $(← instArgsTerm info.toFnDecl) $(mkCIdent (name ++ `sig)))
    return (← genericBinders info.toFnDecl, core, sig)
  let valTerms ← xs.mapM fun x => `(Millipede.Data.toVal $x:ident)
  let args := mkIdent `__mp_args
  let world := mkIdent `__mp_world
  let r := mkIdent `__mp_r
  let argsEq ← `($args = [$valTerms,*])
  let withArgs (body : Term) : CommandElabM Term :=
    info.params.foldrM (init := body) fun (x, ty) acc => do
      `(∃ $(mkIdent x):ident : $(← liftTermElabM ty.lean), $acc)
  let reqBody ← withArgs (← `($argsEq ∧ $pre $xs*))
  let res := mkIdent `__mp_res
  let resParts ← liftTermElabM (tupleParts res info.finals.length)
  let call ← liftTermElabM (callResultTerm info.toFnDecl res world)
  let ensBody ← withArgs (← `($argsEq ∧ ∃ $res:ident : $(← liftTermElabM info.nfResult),
      $r = $call ∧ $post $xs* $resParts*))
  -- a function with a normal form also promises the normal form's result, wherever there is one
  let agree ← info.params.foldrM (init := ← `($argsEq → ∀ $res:ident : $(← liftTermElabM info.nfResult),
      $(← appIdents (mkCIdent name) xs) = some $res → $r = $call)) fun (x, ty) acc => do
    `(∀ $(mkIdent x):ident : $(← liftTermElabM ty.lean), $acc)
  let ensuresFn ← match info.effectful, info.hasEnsures with
    | false, true => `(fun _ $args:ident $world:ident $r:ident => $agree ∧ $ensBody)
    | false, false => `(fun _ $args:ident $world:ident $r:ident => $agree)
    | true, _ => `(fun _ _ _ _ => True)
  let coreSpec := rootIdent (name ++ `coreSpec)
  let specValue ← if info.effectful && info.hasNormalForm then
      liftTermElabM (effectSpecTerm info.toFnDecl sig)
    else `(Millipede.Core.Spec.mk $sig
        (Millipede.Core.Contract.mk (fun _ $args:ident => $reqBody) $ensuresFn))
  elabGenerated (← `(@[expose] public noncomputable def $coreSpec $gBinders* : Millipede.Core.Spec :=
    $specValue)) [name ++ `coreSpec]
  checkGenerated (name ++ `coreSpec) gBinders (← `(($specValue : Millipede.Core.Spec)))
  -- record that `mp` made this `coreSpec`, so that a caller's proof may read it from an importing
  -- module, as it reads `g.Agrees`
  modifyEnv fun env => recordContract env (name ++ `coreSpec) name
  -- externs are answered by the oracle and have no spec in the environment
  let env ← getEnv
  let fnCallees := info.callees.filter fun c => (findFn? env c).all (·.extern?.isNone)
  let calleeSpecs ← liftTermElabM <|
    fnCallees.flatMapM fun c => calleeStatements env info.instanceCalls c `coreSpec
  let specsBody ← calleeSpecs.foldrM (init := ← `(none)) fun (sym, spec) acc => do
    `(if sym = $(quote sym) then some $spec else $acc)
  let specs := rootIdent (name ++ `specs)
  let specsValue ← `(fun sym => $specsBody)
  elabGenerated (← `(@[no_expose] public noncomputable def $specs : Millipede.Core.Specs :=
    $specsValue)) [name ++ `specs]
  checkGenerated (name ++ `specs) #[] specsValue (← `(Millipede.Core.Specs))
  let (safeStmt, contractStmt) ← liftTermElabM do
    let coreSpecApp := appNamed (mkCIdent (name ++ `coreSpec)) (← selfNamedArgs info.toFnDecl)
    return (← forallGeneric info.toFnDecl
        (← `(∀ width, Millipede.Core.Fn.Safe $core width $specs $coreSpecApp)),
      ← forallGeneric info.toFnDecl
        (← `(∀ width, Millipede.Core.Fn.Satisfies $core width $specs $coreSpecApp)))
  elabGenerated (← `(@[no_expose] public def $(rootIdent (name ++ `SafeGoal)) : Prop :=
    $safeStmt)) [name ++ `SafeGoal]
  checkGenerated (name ++ `SafeGoal) #[] safeStmt (← `(Prop))
  elabGenerated (← `(@[no_expose] public def $(rootIdent (name ++ `Contract)) : Prop :=
    $contractStmt)) [name ++ `Contract]
  checkGenerated (name ++ `Contract) #[] contractStmt (← `(Prop))
  liftTermElabM do
    for part in [`specs, `SafeGoal, `Contract] do addEqnLemmas (name ++ part)

/-- Define `f.Agrees`, the agreement of a Core meaning with the normal form, and `f.DenoteEq`,
the statement that the meaning of `f.core` agrees with `f` when the callees' meanings agree with
theirs. The `Agrees` of a generic function takes its parameters as `coreSpec` does, and its
`DenoteEq` is about its instance at every value of them; a call of an instance is read with the
callee's `Agrees` at the instance's arguments. -/
def defineDenoteStatement (info : LocalFn) : CommandElabM Unit := do
  let name := info.name
  let xs := info.paramIdents
  let f := mkCIdent name
  let valTerms ← xs.mapM fun x => `(Millipede.Data.toVal $x:ident)
  let r := mkIdent `__mp_r
  let world := mkIdent `__mp_world
  let (binders, result, call, gBinders) ← liftTermElabM do
    return (← paramBinders info.params, ← info.nfResult, ← callResultTerm info.toFnDecl r world,
      ← genericBinders info.toFnDecl)
  -- the `Agrees` is recorded as `mp`'s below, so a declaration of that name made before must be
  -- refused rather than recorded
  if (← getEnv).contains (name ++ `Agrees) then
    throwError "`{name ++ `Agrees}` is already declared; that name is reserved for the statement \
      `mp def` makes of `{name}`"
  -- stated as an equation with a condition, so that `simp` rewrites a call with it; an effectful
  -- function's agreement is with its normal form against a run's context
  -- the meaning's binder, hygienic as a quotation's `m` is, so that no parameter captures it
  let m := mkIdent (← MonadQuotation.addMacroScope `m)
  let ctx := mkIdent `__mp_ctx
  let nf ← if info.effectful then `($f $ctx $world $xs*) else appIdents f xs
  let ctxBinders ← if info.effectful then
      pure #[← `(bracketedBinder| ($ctx : Millipede.Core.Ctx))] else pure #[]
  let agrees ← `(∀ $binders*, ∀ ($world : Millipede.World), ($nf).isSome = true →
        $m [$valTerms,*] $world = ($nf).map fun ($r : $result) => $call)
  elabGenerated (← `(@[expose] public def $(rootIdent (name ++ `Agrees)) $gBinders* $ctxBinders*
      ($m : Millipede.Core.FnMeaning) : Prop := $agrees)) [name ++ `Agrees]
  checkGenerated (name ++ `Agrees) (gBinders ++ ctxBinders)
    (← `(fun ($m : Millipede.Core.FnMeaning) => ($agrees : Prop)))
  -- record that `mp` made this `Agrees`, now that it is declared, so that a proof may cite it from
  -- an importing module; a definition of that name that `mp` did not make is judged like any other
  modifyEnv fun env => recordContract env (name ++ `Agrees) name
  let env ← getEnv
  let stmt ← liftTermElabM do
    -- an effectful callee is called through the environment, which the normal form reads too
    let agreements ← (pureCallees env info.callees).flatMapM fun c =>
      calleeStatements env info.instanceCalls c `Agrees
    let hyps ← agreements.toArray.mapM fun (sym, agrees) => `($agrees (env $(quote sym)))
    let self := appNamed (mkCIdent (name ++ `Agrees)) (← selfNamedArgs info.toFnDecl)
    let self ← if info.effectful then `($self ⟨width, env, oracle⟩) else pure self
    let concl ← `($self
        (Millipede.Core.Fn.meaning ⟨width, env, oracle⟩
          $(← statedCore info.toFnDecl (coreIdent env name))))
    let stmt ← hyps.foldrM (fun h acc => `($h → $acc)) concl
    forallGeneric info.toFnDecl (← `(∀ (width : Millipede.Core.Width) (env : Millipede.Core.Env)
        (oracle : Millipede.Oracle), $stmt))
  elabGenerated (← `(@[no_expose] public def $(rootIdent (name ++ `DenoteEq)) : Prop :=
      $stmt)) [name ++ `DenoteEq]
  checkGenerated (name ++ `DenoteEq) #[] stmt (← `(Prop))
  liftTermElabM (addEqnLemmas (name ++ `DenoteEq))

/-- The declared cost bound inferred from an inferred number of instructions: the next power of
two from 64, so that most edits of a body leave the declaration as it was. -/
def roundCost (n : Nat) : Nat := Id.run do
  let mut b := 64
  while b < n do b := 2 * b
  return b

/-- Infer the bound on the instructions of one call of a function from its Core term, with the
callees' declared bounds for their calls, and check a written bound against it. Defines
`f.cost`, the declared bound, and `f.CostLe`, the statement that the inferred bound is at most the
declared one, and proves it as `f.cost_le`. The statement names the callees, so `f.CostLe` is
public by name only. -/
def declareCost (info : LocalFn) (written? : Option Term) : CommandElabM LocalFn := do
  let env ← getEnv
  let calleeCost (sym : String) : Nat :=
    ((findSym? env sym).map (·.costBound)).getD ((instanceCost? env info.instances sym).getD 0)
  let bound := Core.Fn.costBound Millipede.declaredCostModel Core.Width.w64 info.body
  let inferred := bound.eval calleeCost
  let declared ← match written? with
    | none => pure (roundCost inferred)
    | some t =>
      let n ← liftTermElabM <| withSealedBodies do
        let e ← elabTermEnsuringType t (some (mkConst ``Nat))
        synthesizeSyntheticMVarsNoPostponing
        let e ← withRef t <| reduceStatic e [info.toFnDecl]
        match e.nat? <|> e.rawNatLit? with
        | some n => pure n
        | none => throwErrorAt t "a cost bound is a number known before the program runs"
      unless inferred ≤ n do
        throwErrorAt t "the declared cost {n} is below the inferred bound {inferred}"
      pure n
  let costName := info.name ++ `cost
  liftTermElabM (addMpDef costName (mkConst ``Nat) (mkNatLit declared) (expose := true))
  -- each callee's cost is the number its declaration record publishes
  let terms := bound.terms.toArray
  let calleeCosts ← terms.mapM fun (sym, _) =>
    `(($(quote sym), $(quote (calleeCost sym))))
  let lookup ← `(fun sym => (([$calleeCosts,*] : List (String × Nat)).lookup sym).getD 0)
  let costLe := info.name ++ `CostLe
  let costStmt ← `((Millipede.Core.Fn.costBound Millipede.declaredCostModel Millipede.Core.Width.w64
      $(coreIdent env info.name)).eval $lookup ≤ $(mkCIdent costName))
  elabGenerated (← `(@[no_expose] public def $(rootIdent costLe) : Prop := $costStmt)) [costLe]
  checkGenerated costLe #[] costStmt (← `(Prop))
  liftTermElabM (addEqnLemmas costLe)
  let _ ← tryProve (info.name ++ `cost_le) (mkCIdent costLe)
    (← `(tactic| (unfold $(mkCIdent costLe):ident; decide)))
  return { info with costBound := declared }

/-- The names `mp def name` or `mp extern` creates for a function, besides the hidden bodies:
its normal form, Core term, signature, contract, cost, statements and contract theorems. -/
def reservedNames (name : Name) : List Name :=
  [name, name ++ `core, name ++ `sig, name ++ `Pre, name ++ `Post, name ++ `cost,
    name ++ `CostLe, name ++ `coreSpec, name ++ `specs, name ++ `SafeGoal, name ++ `Contract,
    name ++ `Agrees, name ++ `DenoteEq, name ++ `spec,
    name ++ `safe, name ++ `contract, name ++ `denote_eq, name ++ `cost_le,
    name ++ `pre_of_isSome, name ++ `triple]

/-- Refuse a command that declares `names` when any of them, or a name that Lean reserves for the
equation lemmas of one of them, is already taken, public or private, because `mp` would then take
that declaration for its own, or fail to make its own. `what` says whose names they are. -/
def refuseTaken (names : List Name) (what : MessageData) : CommandElabM Unit := do
  let env ← getEnv
  for n in names.flatMap fun n => [n, n.str "eq_def", n.str "eq_unfold", n.str "eq_1"] do
    if env.contains n || env.contains (mkPrivateName env n) then
      throwError "`{n}` is already declared; {what} are reserved for `mp`"

/-- Refuse to declare the function `name` when any name it would create is already taken, because
`mp` would then prove theorems against that declaration and record them as the function's
contract. -/
def refuseTakenNames (name : Name) : CommandElabM Unit :=
  refuseTaken (reservedNames name) m!"the names of `{name}`'s normal form, Core term, signature, \
    contract, statements and theorems"

@[command_elab mpDef] def elabMpDef : CommandElab := fun stx => failClosed do
  requireModule stx "mp def"
  liftCoreM (refuseTacticBlocks stx "mp def")
  let inline := !stx[2].isNone
  let id : Ident := ⟨stx[3]⟩
  let name := (← getCurrNamespace) ++ id.getId
  refuseTakenNames name
  let requires? : Option Term := stx[6].getOptional?.map fun r => ⟨r[1]⟩
  let ensures? : Option Term := stx[7].getOptional?.map fun e => ⟨e[1]⟩
  -- a generic function is checked once, with its section variables as its parameters
  let generic ← genericVars (stx[4].getArgs.push stx[10])
  setGenericScope generic
  let (info, body, ids) ← runTerm (!generic.isEmpty) <| withSealedBodies <|
    checkMpDef name stx[4].getArgs ⟨stx[10]⟩ ⟨stx[12]⟩ ensures?.isSome inline
  let instanceCalls ← liftCoreM takeInstances
  let info : LocalFn := { info with generic, instanceCalls,
                                    instances := instanceCalls.map (·.request),
                                    body := { info.body with params := generic.map (·.2) } }
  -- a function that calls an extern, directly or through a callee, has an effect set and no
  -- pure normal form
  let info := { info with
    effects := ← liftCoreM (effectSet name info.callees (declaredEffects stx[5]))
    hasRequires := requires?.isSome && generic.isEmpty }
  -- an effectful function without a trace contract whose body a typed term covers gets the
  -- trivial one, `ensures True`, and so a normal form, whose proofs cost little; `f.Pre` is not
  -- defined yet, and whether a typed term covers the body does not depend on it; the trace is of
  -- the translation that follows
  let covered ← if info.effectful && !info.hasEnsures && info.generic.isEmpty then
      let quiet (sc : Scope) := { sc with opts := sc.opts.setBool `trace.mp.translate false }
      pure (← withScope quiet <| liftTermElabM (typedBody? { info with hasRequires := false } ids body)).isSome
    else pure false
  let (info, ensures?) ← if covered then
      pure ({ info with hasEnsures := true }, some (← `(True)))
    else pure (info, ensures?)
  liftCoreM (refuseUntestedRequires name info.hasNormalForm body)
  if info.effectful && info.params.any (·.2 matches .slice true _ | .ref _ (.window _)) then
    throwErrorAt id "a function that calls an extern takes no exclusive slice or cursor"
  -- the Core term, which importers do not see, and the signature and the contract over Lean
  -- values, which they do; a primed name in the contract is the final value of a `&mut`
  -- parameter
  runTerm (!generic.isEmpty) <| withSealedBodies do
    let core := coreName (← getEnv) name
    addMpDef (hiddenName (← getEnv) core) (mkConst ``Core.Fn) (toExpr info.body) (compile := false)
    addMpDef core (mkConst ``Core.Fn) (mkConst (hiddenName (← getEnv) core)) (compile := false)
    addMpDef (name ++ `sig) (mkConst ``Core.Sig) (toExpr info.sig) (expose := true)
    let pre ← generalizeVars (← elabContract info.params requires?)
    addMpDef (name ++ `Pre) (← inferType pre) pre (expose := true)
    let primed := info.finals.map fun (x, t) => (x.appendAfter "'", t)
    -- an effectful function's postcondition may name `trace`, `events` and `width` too
    let extra ← if info.effectful && info.hasNormalForm then traceNames else pure []
    let post ← generalizeVars (← elabContract (info.params ++ [(`result, info.result)] ++ primed)
      ensures? extra)
    addMpDef (name ++ `Post) (← inferType post) post (expose := true)
  let typed? ← if info.hasNormalForm then liftTermElabM (typedBody? info ids body) else pure none
  if info.hasNormalForm then
    defineNormalForm info.toFnDecl body (guarded := info.hasRequires) (typed?.map (·.2))
  let cost? : Option Term := stx[8].getOptional?.map fun c => ⟨c[1]⟩
  if !generic.isEmpty && cost?.isSome then
    throwErrorAt id "the cost of a generic function is a function of its parameters, which `mp def` infers"
  let info ← if generic.isEmpty then declareCost info cost?
    else pure { info with genericCost := genericCostOf (← getEnv) info }
  let stated := coreStated (← getEnv) info
  if stated then withNamedQuotContext name "statements" (defineCoreStatements info)
  if info.hasNormalForm && stated then
    withNamedQuotContext name "denote" (defineDenoteStatement info)
    if let some (b, _) := typed? then proveTypedDenote info b
  modifyEnv fun env => addLocalFn env info
  if stated then provePreOfSome info
  -- try to prove the specification of the normal form, then the Core statements
  let auto ← liftTermElabM do
    autoTactic info.toFnDecl (← loopWorlds (info.effectful && info.hasNormalForm) body) info.callees
      typed?.isSome
  let specMsg ← if info.hasNormalForm then proveSpec info.toFnDecl auto else pure none
  let coreMsgs ← if stated then
      proveCore info info.callees (if info.hasNormalForm then some auto else none)
    else recordUnstated info
  sealBodies info.toFnDecl
  setGenericScope []
  let msgs := specMsg.toList ++ coreMsgs
  let hint := if specMsg.isSome then
      [m!"Prove the specification with `mp prove {id.getId} by …`."] else []
  unless msgs.isEmpty do
    -- with the specification proved, no later `mp prove` can prove `f.safe`, so it is an error
    if ← safeLeftWithSpec info then
      logErrorAt id m!"{MessageData.joinSep msgs "\n\n"}"
    else
      logWarningAt id m!"{MessageData.joinSep (msgs ++ hint) "\n\n"}"

/-- `tac` with each identifier that names the normal form `f` replaced by the definition that
holds its body, which the goals of `f`'s own proofs name. -/
def withBodyIdent (info : FnDecl) (tac : Syntax) : CommandElabM Syntax := do
  let hidden := hiddenName (← getEnv) info.name
  tac.replaceM fun s => do
    unless s.isIdent do return none
    let names ← try liftCoreM (resolveGlobalConst s) catch _ => pure []
    return if names == [info.name] then some (mkCIdentFrom s hidden) else none

@[command_elab mpProve] def elabMpProve : CommandElab := fun stx => failClosed do
  requireModule stx "mp prove"
  let id : Ident := ⟨stx[2]⟩
  let some decl ← liftCoreM (resolveFn? id)
    | throwErrorAt id "`{id.getId}` is not a Millipede function"
  let some info := findLocal? (← getEnv) decl.name
    | throwErrorAt id "`{decl.name}` is defined in another module, which proves its theorems"
  let name := info.name
  let tac ← `(tactic| ($(⟨← withBodyIdent info.toFnDecl stx[4]⟩):tacticSeq))
  setGenericScope info.generic
  withOwnBodies info.toFnDecl do
    if !info.hasNormalForm || (info.effectful && (← hasTheorem (name ++ `spec))) then
      -- a function without a normal form, or an effectful one whose specification is proved, has
      -- its safety goal proved directly
      if let some msg ← tryProve (name ++ `safe) (mkCIdent (name ++ `SafeGoal)) tac then
        throwErrorAt id msg
    else
      if ← hasTheorem (name ++ `spec) then
        throwErrorAt id "the specification of `{name}` is already proved"
      if let some msg ← proveSpec info.toFnDecl tac then
        throwErrorAt id msg
    let msgs ← if coreStated (← getEnv) info then proveCore info info.callees
      else recordUnstated info
    unless msgs.isEmpty do
      if ← safeLeftWithSpec info then
        logErrorAt id m!"{MessageData.joinSep msgs "\n\n"}"
      else
        logWarningAt id m!"{MessageData.joinSep msgs "\n\n"}"
  setGenericScope []

end Millipede.Meta
