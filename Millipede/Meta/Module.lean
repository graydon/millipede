module

public import Millipede.Meta.Command
public meta import Millipede.Meta.Command

/-!
# The module of Millipede functions

A Lean module that defines Millipede functions is a Millipede module. `currentModule` collects
the current module's own functions, in order of definition, into a `Core.Module`, together with
the signatures of the functions they call from other modules, which it takes from the calls
themselves and so from the callees' declarations. `#mp_module` shows that module, and
`mp module m` defines the constant `m : Core.Module` that holds it. The constant is private to
the module, because it holds every body, so only the module itself or a module that imports it
with `import all` reads it.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

deriving instance Repr for Core.Module
deriving instance ToExpr for Core.Module

mutual
/-- The callees of a term, with their signatures, in order of first call. -/
partial def expCallees : Exp → List (String × Sig)
  | .call (.fn sym) sig _ => [(sym, sig)]
  | .letIn _ bound body => expCallees bound ++ expCallees body
  | .assign _ rhs => expCallees rhs
  | .seq a b => expCallees a ++ expCallees b
  | .ite _ a b => expCallees a ++ expCallees b
  | .matchEnum _ arms => expsCallees arms
  | .switch _ _ arms dflt => expsCallees arms ++ expCallees dflt
  | .loop _ _ _ _ body => expCallees body
  | _ => []

/-- The callees of a list of terms. -/
partial def expsCallees : ExpList → List (String × Sig)
  | .nil => []
  | .cons e es => expCallees e ++ expsCallees es
end

/-- The current module's Millipede functions as a `Core.Module`. A function called but defined in
another module is an import. -/
def currentModule : CoreM Core.Module := do
  let fns := (moduleFns (← getEnv)).map (·.body)
  let defined := fns.map (·.name)
  let called := fns.flatMap (expCallees ·.body)
  let imports := called.foldl (fun acc (sym, sig) =>
    if defined.contains sym || acc.any (·.1 == sym) then acc else acc ++ [(sym, sig)]) []
  return { name := toString (← getMainModule), fns, imports }

/-- `#mp_module` shows the current module's Millipede functions as a `Core.Module`. -/
syntax (name := mpModuleShow) "#mp_module" : command

/-- `mp module m` defines `m : Core.Module`, the current module's Millipede functions, private to
the module. -/
syntax (name := mpModuleDef) "mp " "module " ident : command

/-- `#mp_open` lists the theorems of the current module's Millipede functions that are not proved
yet. -/
syntax (name := mpOpen) "#mp_open" : command

@[command_elab mpOpen] def elabMpOpen : CommandElab := fun stx => do
  let lines := (moduleFns (← getEnv)).filterMap fun info =>
    if info.openClaims.isEmpty then none
    else some m!"{info.name}: {info.openClaims.map (info.name ++ ·)}"
  if lines.isEmpty then logInfoAt stx "every theorem of this module's functions is proved"
  else logInfoAt stx (MessageData.joinSep lines "\n")

@[command_elab mpModuleShow] def elabMpModuleShow : CommandElab := fun stx => do
  let m ← liftCoreM currentModule
  logInfoAt stx m!"{repr m}"

@[command_elab mpModuleDef] def elabMpModuleDef : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[2].getId
  let m ← liftCoreM currentModule
  liftTermElabM do
    addMpDef (mkPrivateName (← getEnv) name) (mkConst ``Core.Module) (toExpr m) (compile := false)

end Millipede.Meta
