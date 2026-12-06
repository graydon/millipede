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
only to a file that sees the module's private part, a file that is not a module or that imports
it with `import all`. It also defines `M.interface : Core.Interface` for the module `M`.
`mp emit "path.o"` writes the current module's object as an ELF relocatable file, compiling the
unit first when `mp unit` has not run, and `mp emit M "path.o"` writes the object of an imported
module's unit. A program is linked by such a file, which only links: it runs `mp emit` and
`mp build`, while `mp def`, `mp prove`, `mp unit` and `mp program` refuse to run there, because
it sees the bodies of the functions it imports.

The compile reads nothing of another module but the interface its unit publishes. A function
called from another module must therefore come from a module that ends with `mp unit`, and its
declaration there gives the signature, the declared cost and stack, and, for a function marked
`inline`, the body the inliner substitutes. A module whose functions' theorems are not all proved
is compiled with a warning that names the functions left, and its unit records them, so that a
link of the unit is refused unless it asks for an executable that no theorem covers.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

deriving instance ToExpr for Core.LinExpr
deriving instance ToExpr for Core.GenericDecl
deriving instance ToExpr for Core.Decl
deriving instance ToExpr for Core.Interface

/-- A compiled unit as a module publishes it: the module's name, the unit's interface, and the
unit's object, which only the private part of the module holds. This is data. -/
structure PublishedUnit where
  /-- the Lean module that compiled the unit -/
  moduleName : Name
  /-- the declarations of the module's exports -/
  interface : Core.Interface
  /-- the functions of the module whose theorems are not all proved -/
  unproved : List Name
  /-- the relocatable object, present in the module itself and in a file that only links -/
  object : Option Obj.Object
  /-- the bodies of the module's generic functions, present where the object is -/
  generics : List Core.Fn := []
  /-- the instances of generic functions the module calls, present where the object is -/
  instances : List Core.Instance := []
  /-- the C functions the module calls, present where the object is -/
  cImports : List String := []
  /-- the declarations the module was compiled against, present where the object is -/
  imports : List Core.Decl := []
  deriving Inhabited

/-- The extension of published units, by module. An importing module sees the interface of each
unit, and only a file that only links sees the object too, so an edit of a body that keeps
the declarations leaves the public part of the module, and so every ordinary importer, as it
was. An importer keeps a unit only from the module that compiled it. -/
initialize unitExt : SimplePersistentEnvExtension PublishedUnit (NameMap PublishedUnit) ←
  registerOwnedExtension {
    addEntryFn := fun m unit => m.insert unit.moduleName unit
    addImportedFn := fun _ => {}
    exportEntriesFnEx? := some fun _ _ entries =>
      let interfaces : Array PublishedUnit :=
        entries.toArray.map fun unit =>
          { unit with object := none, generics := [], instances := [], cImports := [],
                      imports := [] }
      { exported := interfaces, server := interfaces, «private» := entries.toArray }
  } fun _ m unit => unit.moduleName == m

/-- The published unit of the module `moduleName`, if one is visible. -/
def findUnit? (env : Environment) (moduleName : Name) : Option PublishedUnit :=
  (unitExt.getState env).find? moduleName

/-- The declaration of the imported function with symbol `sym`, from the interface of the unit of
the module that defines the function, whatever another unit declares under that symbol. -/
def findPublishedDecl? (env : Environment) (sym : String) : Option Decl := do
  let (_, info) ← (declExt.getState env).toList.find? fun (_, info) =>
    info.extern?.isNone && info.sym == sym
  let idx ← env.getModuleIdxFor? (info.name ++ `sig)
  let unit ← findUnit? env env.header.moduleNames[idx.toNat]!
  Decl.find? unit.interface.exports sym

/-- The declarations of the functions that a module imports, from the interfaces of the units of
the modules that define them. -/
def importDecls (env : Environment) (coreModule : Core.Module) : Except String (List Decl) :=
  let generics := coreModule.instances.map (·.generic) |>.eraseDups |>.filter fun sym =>
    !coreModule.fns.any (·.name == sym)
  (coreModule.imports.map (·.1) ++ generics).mapM fun sym =>
    match findPublishedDecl? env sym with
    | some decl => .ok decl
    | none => .error s!"`{sym}` has no published declaration; the module that defines it ends \
        with `mp unit`, which publishes its interface"

/-- The current module's functions whose theorems are not all proved. -/
def unprovedFns (env : Environment) : List Name :=
  (moduleFns env).filter (!·.proved) |>.map (·.name)

/-- Compile the current module's own functions against the declarations of the functions they
import, with a warning that names the functions whose theorems are not all proved. -/
def compileCurrentUnit (ref : Syntax) : CommandElabM CompiledUnit := do
  let env ← getEnv
  let unproved := unprovedFns env
  unless unproved.isEmpty do
    logWarningAt ref m!"the theorems of {unproved} are not all proved, so no theorem covers \
      this module's object"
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
  | some { interface, object := some object, generics, instances, cImports, imports, .. } =>
    return { interface, object, generics, instances, cImports, imports }
  | _ => compileCurrentUnit ref

/-- `mp unit` compiles the current module and publishes its unit. -/
syntax (name := mpUnit) "mp " &"unit" : command

/-- `mp emit "path.o"` writes the current module's object file, and `mp emit M "path.o"` the
object of the imported module `M`'s unit, which a file that only links sees. -/
syntax (name := mpEmit) "mp " "emit " (ident)? str : command

@[command_elab mpUnit] def elabMpUnit : CommandElab := fun stx => do
  requireModule stx "mp unit"
  let env ← getEnv
  if (findUnit? env env.mainModule).isSome then
    throwErrorAt stx "this module's unit is already published"
  refuseTaken [env.mainModule ++ `interface] m!"the names of the module's interface"
  let unit ← compileCurrentUnit stx
  -- the interface's constant first, so that the unit is published only once it is made
  liftTermElabM do
    addMpDef (env.mainModule ++ `interface) (mkConst ``Core.Interface) (toExpr unit.interface)
      (expose := true)
  modifyEnv fun env => unitExt.addEntry env
    { moduleName := env.mainModule, interface := unit.interface, unproved := unprovedFns env,
      object := some unit.object, generics := unit.generics, instances := unit.instances,
      cImports := unit.cImports, imports := unit.imports }

@[command_elab mpEmit] def elabMpEmit : CommandElab := fun stx => do
  let path := stx[3].isStrLit?.getD ""
  match stx[2].getOptional? with
  | none => Emit.writeObjectFile path (← currentUnit stx).object
  | some moduleId =>
    match findUnit? (← getEnv) moduleId.getId with
    | some { object := some object, .. } => Emit.writeObjectFile path object
    | some _ => throwErrorAt moduleId "the object of `{moduleId.getId}` is not visible; it is \
        read by a file that only links, which is not a module"
    | none => throwErrorAt moduleId "`{moduleId.getId}` publishes no unit"

end Millipede.Meta
