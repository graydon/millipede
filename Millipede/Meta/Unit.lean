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

`mp unit` ends a Millipede module. It compiles the module's own functions for x86-64 Linux, or for
each target that `set_option mp.targets "x86_64-linux aarch64-linux"` lists, once per target, with
`Driver.compileUnit`, against the declarations of the functions they call from other modules, and
publishes the compiled unit: its interface to every module that imports this one, and its object
only to a file that sees the module's private part, a file that is not a module or that imports
it with `import all`. It also defines `M.interface : Core.Interface` for the module `M`.
`mp emit "path.o"` writes the current module's object as an ELF relocatable file, compiling the
unit first when `mp unit` has not run, and `mp emit M "path.o"` writes the object of an imported
module's unit. A program is linked by such a file, which only links: it runs `mp emit` and
`mp build`, while `mp def`, `mp prove`, `mp unit` and `mp program` refuse to run there, because
it sees the bodies of the functions it imports.

The published interface leaves out the declarations of the module's private functions, whose
symbols an object file that `mp emit` writes holds as local ones.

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
deriving instance ToExpr for Core.SizeLin
deriving instance ToExpr for Core.GenericDecl
deriving instance ToExpr for Core.Decl
deriving instance ToExpr for Core.Interface

/-- The name of the default target, x86-64 Linux. -/
def defaultTarget : String := X64.linuxToolchain.name

/-- `set_option mp.targets "aarch64-linux riscv64-linux"` lists the targets that `mp unit` compiles
the module for, each named as `Millipede.toolchainNamed?` names it, once each. The unit of the
first target gives the module's `interface` constant. The default is x86-64 Linux alone. -/
register_option mp.targets : String := {
  defValue := "x86_64-linux"
  descr := "the targets `mp unit` compiles the module for, separated by spaces"
}

/-- `set_option mp.optReport true` makes `mp unit` report, for the first target, what each of the
backend's optimiser passes did to each function, as counts of instructions. -/
register_option mp.optReport : Bool := {
  defValue := false
  descr := "report what the optimiser's passes did to each function at `mp unit`"
}

/-- The names of the targets that `mp.targets` lists, or the name that no target has. -/
def requestedTargetNames (opts : Options) : Except String (List String) :=
  (mp.targets.get opts |>.splitOn " " |>.filter (· != "")).mapM fun name =>
    if (toolchainNamed? name).isSome then .ok name
    else .error s!"`{name}` is not a target; the targets are {toolchains.map (·.name)}"

/-- A compiled unit as a module publishes it: the module's name, the unit's interface, and the
unit's object, which only the private part of the module holds. This is data. -/
structure PublishedUnit where
  /-- the Lean module that compiled the unit -/
  moduleName : Name
  /-- the name of the target the unit was compiled for -/
  target : String := defaultTarget
  /-- the declarations of the module's exports -/
  interface : Core.Interface
  /-- the functions of the module whose theorems are not all proved -/
  unproved : List Name
  /-- the relocatable object, present in the module itself and in a file that only links -/
  object : Option Obj.Object
  /-- the bodies of the module's generic functions, present where the object is -/
  generics : List Core.Fn := []
  /-- the instances each generic function of the module calls, present where the object is -/
  genericCalls : List (String × List Core.Instance) := []
  /-- the instances of generic functions the module calls, present where the object is -/
  instances : List Core.Instance := []
  /-- the C functions the module calls, present where the object is -/
  cImports : List String := []
  /-- the declarations the module was compiled against, present where the object is -/
  imports : List Core.Decl := []
  /-- the symbols of the module's private functions, present where the object is: the interface
  of the public part leaves their declarations out, and an object file holds them as local
  symbols -/
  privateSyms : List String := []
  deriving Inhabited

/-- The interface `interface` without the declarations of the symbols `hidden`, the module's
private functions, as an importer sees it. -/
def publicInterface (interface : Core.Interface) (hidden : List String) : Core.Interface :=
  { interface with exports := interface.exports.filter (!hidden.contains ·.name) }

/-- The object `obj` with the symbols `hidden`, the module's private functions, made local, as an
object file holds them, so that no other object links to them. The verified link reads the unit's
object, where they are global under their private names, which no other module's compile calls,
because no importer sees their declarations. -/
def localizeSymbols (obj : Obj.Object) (hidden : List String) : Obj.Object :=
  { obj with symbols := obj.symbols.map fun sym =>
      if sym.def?.isSome && hidden.contains sym.name then { sym with global := false } else sym }

/-- The symbols of the current module's private functions. -/
def privateSymbols (env : Environment) : List String :=
  (moduleFns env).filter (isPrivateName ·.name) |>.map (·.sym)

/-- The key of the unit of a module for a target: the module's name for the default target, so
that a module compiled for it alone is keyed as before, and the name under the target otherwise. -/
def unitKey (moduleName : Name) (target : String) : Name :=
  if target == defaultTarget then moduleName else moduleName.str target

/-- The extension of published units, by module and target. An importing module sees the interface of each
unit, and only a file that only links sees the object too, so an edit of a body that keeps
the declarations leaves the public part of the module, and so every ordinary importer, as it
was. An importer keeps a unit only from the module that compiled it. -/
initialize unitExt : SimplePersistentEnvExtension PublishedUnit (NameMap PublishedUnit) ←
  registerOwnedExtension {
    addEntryFn := fun m unit => m.insert (unitKey unit.moduleName unit.target) unit
    addImportedFn := fun _ => {}
    exportEntriesFnEx? := some fun _ _ entries =>
      let interfaces : Array PublishedUnit :=
        entries.toArray.map fun unit =>
          { unit with interface := publicInterface unit.interface unit.privateSyms,
                      object := none, generics := [], genericCalls := [], instances := [],
                      cImports := [], imports := [], privateSyms := [] }
      { exported := interfaces, server := interfaces, «private» := entries.toArray }
  } fun _ m unit => unit.moduleName == m

/-- The published unit of the module `moduleName` for a target, the default one unless given, if
one is visible. -/
def findUnit? (env : Environment) (moduleName : Name) (target : String := defaultTarget) :
    Option PublishedUnit :=
  (unitExt.getState env).find? (unitKey moduleName target)

/-- The declaration of the imported function with symbol `sym`, from the interface of the unit of
the module that defines the function, whatever another unit declares under that symbol. -/
def findPublishedDecl? (env : Environment) (sym : String) (target : String := defaultTarget) :
    Option Decl := do
  let (_, info) ← (declExt.getState env).toList.find? fun (_, info) =>
    info.extern?.isNone && info.sym == sym
  let idx ← env.getModuleIdxFor? (info.name ++ `sig)
  let unit ← findUnit? env env.header.modules[idx.toNat]!.module target
  Decl.find? unit.interface.exports sym

/-- The declarations of the C functions that the functions in `fns` call, each from the bounds
that its `mp extern c` declares. -/
def cDecls (env : Environment) (fns : List Core.Fn) : List Decl :=
  (fns.flatMap fun fn => Lower.externSites fn.body).eraseDups.filterMap fun (sym, sig) =>
    (findCSym? env sym).map fun c => Driver.cDecl sym sig c.declaredCost? c.declaredStack?

/-- The declarations a module is compiled against: those of the functions that it imports, from
the interfaces of the units of the modules that define them, and those of the C functions that it
and the `inline` bodies of those imports call, from the bounds their `mp extern c` declares. A C
function is trusted to realise its declaration, as an import is. -/
def importDecls (env : Environment) (target : String) (coreModule : Core.Module) :
    Except String (List Decl) := do
  let generics := coreModule.instances.map (·.generic) |>.eraseDups |>.filter fun sym =>
    !coreModule.fns.any (·.name == sym)
  let imported ← (coreModule.imports.map (·.1) ++ generics).mapM fun sym =>
    match findPublishedDecl? env sym target with
    | some decl => .ok decl
    | none => .error s!"`{sym}` has no published declaration for {target}; the module that \
        defines it ends with `mp unit`, which publishes its interface, and lists {target} in \
        `mp.targets`"
  return imported ++ cDecls env (coreModule.fns ++ imported.filterMap (·.inlineBody))

/-- The current module's functions whose theorems are not all proved. -/
def unprovedFns (env : Environment) : List Name :=
  (moduleFns env).filter (!·.proved) |>.map (·.name)

/-- Compile the current module's own functions for a target against the declarations of the
functions they import for it. -/
def compileCurrentUnitFor (ref : Syntax) (toolchain : Toolchain) : CommandElabM CompiledUnit := do
  let env ← getEnv
  let coreModule ← liftCoreM currentModule
  let imports ← match importDecls env toolchain.name coreModule with
    | .ok decls => pure decls
    | .error msg => throwErrorAt ref "the module is refused: {msg}"
  match Driver.compileUnit toolchain imports coreModule with
  | .ok unit => return unit
  | .error msg => throwErrorAt ref "the module is refused ({toolchain.name}): {msg}"

/-- The names of the targets that `mp.targets` lists, at least one. -/
def requestedTargets (ref : Syntax) : CommandElabM (List String) := do
  match requestedTargetNames (← getOptions) with
  | .ok [] => throwErrorAt ref "`mp.targets` lists no target"
  | .ok names => return names
  | .error msg => throwErrorAt ref "{msg}"

/-- Compile the current module's own functions for each requested target, with a warning that
names the functions whose theorems are not all proved. -/
def compileCurrentUnits (ref : Syntax) : CommandElabM (List (String × CompiledUnit)) := do
  let unproved := unprovedFns (← getEnv)
  unless unproved.isEmpty do
    logWarningAt ref m!"the theorems of {unproved} are not all proved, so no theorem covers \
      this module's object"
  (← requestedTargets ref).mapM fun name => do
    let some toolchain := toolchainNamed? name
      | throwErrorAt ref "`{name}` is not a target"
    return (name, ← compileCurrentUnitFor ref toolchain)

/-- The current module's unit for a target: the one `mp unit` published, or a fresh compile. -/
def currentUnit (ref : Syntax) (toolchain : Toolchain) : CommandElabM CompiledUnit := do
  let env ← getEnv
  match findUnit? env env.mainModule toolchain.name with
  | some { interface, object := some object, generics, genericCalls, instances, cImports, imports,
      .. } =>
    return { interface, object, generics, genericCalls, instances, cImports, imports }
  | _ => compileCurrentUnitFor ref toolchain

/-- Log what the optimiser did to each of the current module's functions for a target. -/
def logOptReport (ref : Syntax) (toolchain : Toolchain) : CommandElabM Unit := do
  let coreModule ← liftCoreM currentModule
  let env ← getEnv
  let report : Except String (List String) := do
    Driver.optReport toolchain (← importDecls env toolchain.name coreModule) coreModule
  match report with
  | .ok lines => logInfoAt ref m!"the optimiser ({toolchain.name}):\n{"\n".intercalate lines}"
  | .error msg => logWarningAt ref m!"the optimiser's report failed: {msg}"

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
  let units ← compileCurrentUnits stx
  let some (_, first) := units.head?
    | throwErrorAt stx "`mp.targets` lists no target"
  if mp.optReport.get (← getOptions) then
    if let some toolchain := (← requestedTargets stx).head?.bind toolchainNamed? then
      logOptReport stx toolchain
  -- the interface's constant first, so that the unit is published only once it is made
  liftTermElabM do
    addMpDef (env.mainModule ++ `interface) (mkConst ``Core.Interface)
      (toExpr (publicInterface first.interface (privateSymbols env))) (expose := true)
  for (target, unit) in units do
    modifyEnv fun env => unitExt.addEntry env
      { moduleName := env.mainModule, target := target, interface := unit.interface,
        unproved := unprovedFns env, object := some unit.object, generics := unit.generics,
        genericCalls := unit.genericCalls,
        instances := unit.instances, cImports := unit.cImports, imports := unit.imports,
        privateSyms := privateSymbols env }

@[command_elab mpEmit] def elabMpEmit : CommandElab := fun stx => do
  let `(mp emit $[$module?:ident]? $pathLit:str) := stx | throwUnsupportedSyntax
  let path := pathLit.getString
  match module? with
  | none =>
    let some toolchain := (← requestedTargets stx).head?.bind toolchainNamed?
      | throwErrorAt stx "`mp.targets` lists no target"
    Emit.writeObjectFile path
      (localizeSymbols (← currentUnit stx toolchain).object (privateSymbols (← getEnv)))
  | some moduleId =>
    match findUnit? (← getEnv) moduleId.getId with
    | some { object := some object, privateSyms, .. } =>
      Emit.writeObjectFile path (localizeSymbols object privateSyms)
    | some _ => throwErrorAt moduleId "the object of `{moduleId.getId}` is not visible; it is \
        read by a file that only links, which is not a module"
    | none => throwErrorAt moduleId "`{moduleId.getId}` publishes no unit"

end Millipede.Meta
