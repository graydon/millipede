module

public import Millipede.Meta.Registry
public meta import Millipede.Meta.Registry

/-!
# Place aliases

A place alias is a name that the elaborator replaces by a place wherever it is used, so it gives
access to the place in place without a reference that could be stored or returned. Core never
sees an alias, and the Core term and the normal form of a use are those of the place written out.

An accessor is the alias that a function declares: `mp def inline cell (p : &mut Pool) (k : usize)
: &mut UInt64 := &mut p.cells[k]` names a place of its reference parameter, and each use
`cell (&mut r.pool) i` stands for the place `r.pool.cells[i]`. The accessor's record, `AccessorDecl`,
holds the place over the parameters and is published, as an `inline` function publishes its body,
so a module that imports the accessor's module expands it one module at a time. The precondition
`cell.Pre` is an obligation of each statement that uses the accessor, which the normal form tests
with a `require` statement before the statement and which the Core term leaves out.

The element of a loop over an array, `for x in &mut a`, is the other alias, which the checker of
loops binds to element `i` of `a`, and which this file has the shared helpers for.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean

instance : Inhabited Pl := ⟨.var 0 .anonymous .unit⟩

/-- The record of an accessor, which is data published to importing modules: the parameters, the
reference type of the place, and the place over the parameters, in which parameter `k` is the
variable with unique id `k`. -/
structure AccessorDecl where
  /-- the Lean name of the accessor, the prefix of its precondition `name.Pre` -/
  name : Name
  /-- the parameters, with their names and types -/
  params : List (Name × MTy)
  /-- the type of a use, `&mut T` or `&T` -/
  result : MTy
  /-- the place, rooted at a reference parameter, whose indices are value parameters or numerals -/
  place : Pl
  /-- whether the accessor has a `requires` clause, which each use then tests -/
  hasRequires : Bool
  deriving Inhabited

/-- The extension of accessor records, of this module's accessors and of every imported module's.
A record counts only when it comes from the module that defines the accessor's precondition. -/
initialize accessorExt : SimplePersistentEnvExtension AccessorDecl (NameMap AccessorDecl) ←
  registerOwnedExtension {
    addEntryFn := fun m acc => m.insert acc.name acc
    addImportedFn := fun _ => {}
  } fun env m acc => definedIn env m (acc.name ++ `Pre)

/-- The accessor that the identifier `f` names, found through its precondition `f.Pre` as Lean
resolves names, so an accessor of another module is named as its functions are. -/
def resolveAccessor? (f : Syntax) : CoreM (Option AccessorDecl) := do
  unless f.isIdent do return none
  let pre ← try pure (some (← realizeGlobalConstNoOverload (mkIdentFrom f (f.getId ++ `Pre))))
    catch _ => pure none
  let accessors := accessorExt.getState (← getEnv)
  return pre.bind fun n => accessors.find? n.getPrefix

/-- The `require` statements of the accessors used by the statement being checked, newest
first. The checker of a block collects them around each statement. -/
initialize requireExt : EnvExtension (List St) ← registerEnvExtension (pure [])

/-- Run `x`, the check of one statement, and give back the `require` statements of the accessors
it uses, in order, with those of an enclosing statement kept aside meanwhile. -/
def withRequires {α : Type} (x : StateRefT Nat Elab.TermElabM α) :
    StateRefT Nat Elab.TermElabM (α × List St) := do
  let outer := requireExt.getState (← getEnv)
  modifyEnv (requireExt.setState · [])
  let a ← x
  let mine := requireExt.getState (← getEnv)
  modifyEnv (requireExt.setState · outer)
  return (a, mine.reverse)

/-- The place an accessor's place names when its parameters are given `args`: a reference
parameter is replaced by the place its argument borrows, and a value parameter by its argument. -/
partial def Pl.instantiate (args : Array Ex) : Pl → Option Pl
  | .deref (.var k ..) _ => match args[k]? with
    | some (.borrow _ p) => some p
    | _ => none
  | .field base k f ty => return .field (← base.instantiate args) k f ty
  | .index base i ty => do
    let i ← match i with
      | .var k .. => args[k]?
      | .lit .. => pure i
      | _ => none
    return .index (← base.instantiate args) i ty
  | _ => none

/-- The place of a use of the accessor `acc` with the checked arguments `args`, whose precondition
the statement of the use then requires. -/
def useAccessor (stx : Syntax) (acc : AccessorDecl) (args : List Ex) : CoreM Pl := do
  let some p := acc.place.instantiate args.toArray
    | throwErrorAt stx "the arguments of the accessor `{acc.name}` do not name a place"
  if acc.hasRequires then
    modifyEnv (requireExt.modifyState · (.require (acc.name ++ `Pre) args :: ·))
  return p

/-- Whether every index of a place is a numeral or a variable that `fixed` holds of, so that the
place names the same part wherever an alias of it is used. -/
def Pl.fixedIndices (fixed : Nat → Bool) : Pl → Bool
  | .var .. => true
  | .field base .. | .deref base _ => base.fixedIndices fixed
  | .index base i _ =>
    base.fixedIndices fixed && match i with
      | .lit .. => true
      | .var id .. => fixed id
      | _ => false

/-- The statements of a block, and of the blocks inside them. -/
partial def allStmts (b : List St) : List St :=
  b.flatMap fun st => st :: match st with
    | .ite _ t e => allStmts t ++ allStmts e
    | .loop _ _ _ _ _ _ body => allStmts body
    | .matchEnum _ arms => arms.flatMap fun (.mk _ _ _ _ body) => allStmts body
    | .switch _ cases dflt => cases.flatMap (allStmts ·.2) ++ allStmts dflt
    | _ => []

/-- The names a block binds, in it and in the blocks inside it. -/
def blockBinds (b : List St) : List Name :=
  (allStmts b).flatMap fun
    | .letDecl _ x .. | .loop _ x .. => [x]
    | .matchEnum _ arms => arms.filterMap fun (.mk _ _ x _ _) => x
    | _ => []

/-- Refuse a body that uses an accessor with a precondition when the function has no normal form,
which is where the precondition is tested. -/
def refuseUntestedRequires (fn : Name) (hasNormalForm : Bool) (body : List St) : CoreM Unit := do
  if !hasNormalForm && (allStmts body).any (· matches .require ..) then
    throwError "`{fn}` calls an extern and has no `ensures`, so it has no normal form to test the \
      precondition of an accessor it uses; give it an `ensures` clause"

end Millipede.Meta
