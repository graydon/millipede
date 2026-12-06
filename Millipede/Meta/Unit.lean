module

public import Millipede.Meta.Module
public import Millipede.Compile.Driver
public import Millipede.Object.Emit
public import Millipede.Target.Target
public meta import Millipede.Meta.Module
public meta import Millipede.Compile.Driver
public meta import Millipede.Object.Emit
public meta import Millipede.Target.Target

/-!
# Compiling one module

`mp unit` ends a Millipede module. It compiles the module's own functions for x86-64 Linux with
`Driver.compileUnit`, against the declarations of the functions they call from other modules, and
publishes the compiled unit: its interface to every module that imports this one, and its object
to a module that imports this one with `import all`, which is how a program's link reads it. It
also defines `M.interface : Core.Interface` for the module `M`. `mp emit "path.o"` writes the
current module's object as an ELF relocatable file, compiling the unit first when `mp unit` has
not run.

The compile reads nothing of another module but the interface its unit publishes. A function
called from another module must therefore come from a module that ends with `mp unit`, and its
declaration there gives the signature, the declared cost and stack, and, for a function marked
`inline`, the body the inliner substitutes. A module whose functions' theorems are not all
proved is refused, with a message that names the functions left.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

deriving instance ToExpr for Core.LinExpr
deriving instance ToExpr for Core.Decl
deriving instance ToExpr for Core.Interface

/-- A compiled unit as a module publishes it: the module's name, the unit's interface, and the
unit's object, which only the private part of the module holds. This is data. -/
structure PublishedUnit where
  /-- the Lean module that compiled the unit -/
  moduleName : Name
  /-- the declarations of the module's exports -/
  interface : Core.Interface
  /-- the relocatable object, present in the module itself and in a module that imports it with
  `import all` -/
  object : Option Obj.Object
  deriving Inhabited

/-- The extension of published units, by module. An importing module sees the interface of each
unit, and only an importer with `import all` sees the object too, so an edit of a body that keeps
the declarations leaves the public part of the module, and so every ordinary importer, as it
was. -/
initialize unitExt : SimplePersistentEnvExtension PublishedUnit (NameMap PublishedUnit) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m unit => m.insert unit.moduleName unit
    addImportedFn := fun mods =>
      mods.foldl (fun m es => es.foldl (fun m unit => m.insert unit.moduleName unit) m) {}
    exportEntriesFnEx? := some fun _ _ entries =>
      let interfaces : Array PublishedUnit :=
        entries.toArray.map fun unit => { unit with object := none }
      { exported := interfaces, server := interfaces, «private» := entries.toArray }
  }

/-- The published unit of the module `moduleName`, if one is visible. -/
def findUnit? (env : Environment) (moduleName : Name) : Option PublishedUnit :=
  (unitExt.getState env).find? moduleName

/-- The declaration of the function with symbol `sym` among the interfaces of the units visible
from the current module. -/
def findPublishedDecl? (env : Environment) (sym : String) : Option Decl :=
  (unitExt.getState env).foldl (init := none) fun found _ unit =>
    found <|> Decl.find? unit.interface.exports sym

/-- The declarations of the functions that a module imports, from the interfaces of the units of
the modules that define them. -/
def importDecls (env : Environment) (coreModule : Core.Module) : Except String (List Decl) :=
  coreModule.imports.mapM fun (sym, _) =>
    match findPublishedDecl? env sym with
    | some decl => .ok decl
    | none => .error s!"`{sym}` has no published declaration; the module that defines it ends \
        with `mp unit`, which publishes its interface"

/-- Compile the current module's own functions against the declarations of the functions they
import, refusing a module whose theorems are not all proved. -/
def compileCurrentUnit (ref : Syntax) : CommandElabM CompiledUnit := do
  let env ← getEnv
  let unproved := (moduleFns env).filter (!·.proved) |>.map (·.name)
  unless unproved.isEmpty do
    throwErrorAt ref "the theorems of {unproved} are not all proved, so the module is not \
      compiled"
  let coreModule ← liftCoreM currentModule
  let imports ← match importDecls env coreModule with
    | .ok decls => pure decls
    | .error msg => throwErrorAt ref "the module is refused: {msg}"
  match Driver.compileUnit X64.linuxToolchain imports coreModule with
  | .ok unit => return unit
  | .error msg => throwErrorAt ref "the module is refused: {msg}"

/-- The current module's unit: the one `mp unit` published, or a fresh compile. -/
def currentUnit (ref : Syntax) : CommandElabM CompiledUnit := do
  let env ← getEnv
  match findUnit? env env.mainModule with
  | some { interface, object := some object, .. } => return { interface, object }
  | _ => compileCurrentUnit ref

/-- `mp unit` compiles the current module and publishes its unit. -/
syntax (name := mpUnit) "mp " &"unit" : command

/-- `mp emit "path.o"` writes the current module's object file. -/
syntax (name := mpEmit) "mp " "emit " str : command

@[command_elab mpUnit] def elabMpUnit : CommandElab := fun stx => do
  let env ← getEnv
  if (findUnit? env env.mainModule).isSome then
    throwErrorAt stx "this module's unit is already published"
  let unit ← compileCurrentUnit stx
  modifyEnv fun env => unitExt.addEntry env
    { moduleName := env.mainModule, interface := unit.interface, object := some unit.object }
  liftTermElabM do
    addMpDef (env.mainModule ++ `interface) (mkConst ``Core.Interface) (toExpr unit.interface)
      (expose := true)

@[command_elab mpEmit] def elabMpEmit : CommandElab := fun stx => do
  let path := stx[2].isStrLit?.getD ""
  let unit ← currentUnit stx
  Emit.writeObjectFile path unit.object

end Millipede.Meta
