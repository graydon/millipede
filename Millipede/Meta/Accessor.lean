module

public import Millipede.Meta.Command
public meta import Millipede.Meta.Command

/-!
# Declaring accessors

`mp def inline f (params) requires P : &mut T := &mut place` declares an accessor, a function whose
result is a reference into one of its reference parameters. Each use of `f` stands for the place
itself, so a caller reads, writes and borrows the place in place, and the reference never outlives
the statement that uses it. `f` makes no Core function, symbol or normal form. It makes its
precondition `f.Pre`, which each statement that uses `f` requires, its signature `f.sig`, and its
declaration record, which holds the place as the published inline body of an
`inline` function, so that an importing module expands `f` as its own module does.

The place is a field or element path into one reference parameter, the root, whose indices are
value parameters or numerals. A value parameter appears in the place at most once, so a use
evaluates each argument once, where the place reads it. A place of a parameter passed by value, or
of a local of the accessor, would not outlive the call, so it is refused.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- Whether a type or a term is written as a reference, `&mut t` or `&t`: the result type that makes
an `mp def` an accessor, and the form of an accessor's body. -/
partial def isRefResult (stx : Term) : Bool :=
  match stx with
  | `(($t)) => isRefResult t
  | `(&[$_]) | `(&mut [$_]) => false
  | `(&mut $_) | `(&$_) => true
  | _ => false

/-- Check that the place `p` of an accessor with parameters `params`, in which parameter `k` is the
variable with unique id `k`, is a path into a reference parameter whose indices are value
parameters, each used once, or numerals. Returns the ids of the value parameters it uses. -/
partial def checkAccessorPlace (stx : Syntax) (params : List (Name × MTy)) (exclusive : Bool) :
    Pl → CheckM (List Nat)
  | .deref (.var _ x (.ref rootExclusive _)) _ => do
    if exclusive && !rootExclusive then
      throwErrorAt stx "an accessor that gives `&mut` names a place of a `&mut` parameter, but \
        `{x}` is shared"
    return []
  | .var _ x _ =>
    throwErrorAt stx "the place of an accessor is a part of a reference parameter; `{x}` is passed \
      by value, so a reference to it would outlive the call"
  | .field base .. | .deref base _ => checkAccessorPlace stx params exclusive base
  | .index base i _ => do
    let used ← checkAccessorPlace stx params exclusive base
    match i with
    | .lit .. => return used
    | .var k x (.scalar _) =>
      if used.contains k then
        throwErrorAt stx "the parameter `{x}` is used twice in the place of an accessor, which \
          evaluates each argument once"
      return k :: used
    | _ => throwErrorAt stx "an index of the place of an accessor is a value parameter or a numeral"

/-- Check an accessor's signature and body: its parameters, its reference result and its place,
with the ids of its parameters numbered from zero. -/
def checkAccessor (name : Name) (binders : Array Syntax) (resultStx bodyStx : Term) :
    TermElabM FnDecl := do
  let go : CheckM FnDecl := do
    let params ← readParams binders
    let result ← checkType resultStx
    let .ref exclusive _ := result | throwErrorAt resultStx "an accessor gives a reference"
    let mut ctx : CheckCtx := { vars := [], result, inLoop := false }
    for (x, ty) in params do
      ctx := (← bindVar ctx x ty (ty matches .ref true _)).2
    unless isRefResult bodyStx do
      throwErrorAt bodyStx "the body of an accessor is the place it names, `&mut p` or `&p`"
    let (body, reqs) ← withRequires (checkExpr ctx bodyStx (some result))
    unless reqs.isEmpty do
      throwErrorAt bodyStx "the place of an accessor uses no accessor with a precondition"
    let .borrow _ place := body | throwErrorAt bodyStx "an accessor names a place"
    discard <| checkAccessorPlace bodyStx params exclusive place
    let sig : Core.Sig := { params := params.map (·.2.core), result := result.core }
    return { name, sym := toString name, params, result, sig, hasEnsures := false, inline := true,
             accessor? := some (place, false) }
  go.run' 0

/-- Elaborate an `mp def` whose result is a reference as an accessor, and leave every other `mp def`
to `elabMpDef`. -/
@[command_elab mpDef] def elabAccessor : CommandElab := fun stx => do
  let view ← MpDefView.read stx
  unless isRefResult view.result do throwUnsupportedSyntax
  failClosed do
  requireModule stx "mp def"
  let id := view.id
  let name := (← getCurrNamespace) ++ id.getId
  unless view.inline do
    throwErrorAt id "a function whose result is a reference is an accessor, whose place its \
      module's interface publishes; mark it `inline`"
  unless view.effects?.isNone && view.ensures?.isNone && view.cost?.isNone do
    throwErrorAt id "an accessor names a place, so it has no `effects`, `ensures` or `cost`"
  refuseTaken [name, name ++ `sig, name ++ `Pre]
    m!"the names of the accessor `{name}`, its signature and its precondition"
  let requires? := view.requires?
  let acc ← liftTermElabM do
    let acc ← checkAccessor name view.binders view.result view.body
    let pre ← elabContract acc.params requires?
    addMpDef (name ++ `Pre) (← inferType pre) pre (expose := true)
    setReducibleAttribute (name ++ `Pre)
    -- the signature, which makes this module the owner of the declaration record
    addMpDef (name ++ `sig) (mkConst ``Core.Sig) (toExpr acc.sig) (expose := true)
    return { acc with accessor? := acc.accessor?.map fun (p, _) => (p, requires?.isSome) }
  modifyEnv (declExt.addEntry · acc)

end Millipede.Meta
