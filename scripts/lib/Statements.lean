import Lean
import Millipede
import Millipede.Lib
import Millipede.Examples

/-!
The audit's two readers of the built library. Both read imported environments with plain input and
output, so the file holds no elaborator code; it is the one Lean file outside the elaborator that
the scanners allow to load modules (`import_exempt` of scripts/lib/modularity-patterns.sh).

With no arguments it prints the name of every unproved claim of the library, one per line after
`STATEMENT `. A claim is a definition in a module of `Millipede`, the Millipede library of arenas or
the examples, whose name ends in `Statement` and whose type, after its binders, is `Prop`.
`scripts/audit.sh` runs this file with `lean --run` and compares the list with the open-claims files.

With `--audit-code` and module names it audits, from what the build made and independently of how
the source is spelled, that no code outside `Millipede/Meta/` runs at elaboration or load time,
which the line scanners of scripts/lib/modularity-patterns.sh check only for the spellings they
know. It imports the modules, all their data and none through `import all` (the import is the
`private` level, the default, which holds the private constants too), and audits every imported
module that is neither Lean's own (its `.olean` lies in the toolchain) nor under `Millipede.Meta`.
Such a module must not
- import a module of Lean's own other than those of `Init` and `Std`;
- declare an `unsafe` constant;
- declare a constant whose type, or whose value if it is a definition, mentions a constant of a
  module of `Lean` or `Lake`: the elaborator's monads, its environment, its simplification
  procedures and every other part of it;
- declare a constant whose type, or whose value if it is a definition, mentions a constant under
  `Lean` that `Init` or `Std` declares, outside the logic of `leanLogicPrefixes`: the syntax,
  macros and parsers that a macro, a syntax declaration or notation is made of, `local` ones too;
- declare a constant whose type mentions input and output (`IO`, `EIO`, `BaseIO`, `IO.*`), or whose
  type or value mentions a constant whose type does, except the entry points `ioAllowed` lists;
- give a constant an attribute that runs it at load time, implements it outside Lean or by other
  code, or exports it to C, or run code when it is loaded;
- declare an instance of `Millipede.Linear` or `Millipede.Data` for a type that another module
  defines, which would change that type's linearity or layout for every module that imports it;
- add entries to an environment extension other than those listed on standard input, one full name
  a line (scripts/lib/code-audit-extensions.txt). This is how a registered simplification
  procedure, an elaborator attribute or any other registry write is found, whatever its name.
Each finding is printed after `CODE `, and the exit code is 1 when there is one. Modules whose
constants clash, such as a seeded copy of an example, do not import together: a module that a failed
import names is put off to a later import, and a group that fails otherwise is split.
`scripts/test-meta-audit.sh` runs it on every module of the library and shows, with seeded modules,
that each refusal fires.
-/

open Lean

/-- The claims of the library, as `scripts/audit.sh` reads them. -/
def listClaims : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Millipede }, { module := `Millipede.Lib },
    { module := `Millipede.Examples }] {}
  let mut found : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let some moduleName := env.header.moduleNames[moduleIdx.toNat]? | continue
    unless (`Millipede).isPrefixOf moduleName do continue
    let .defnInfo defn := info | continue
    let .str _ last := name | continue
    unless last.endsWith "Statement" do continue
    if defn.type.getForallBody.isProp then found := found.push name
  for name in found.qsort (·.toString < ·.toString) do
    IO.println s!"STATEMENT {name}"

namespace CodeAudit

/-- The constants of input and output, whose mention in a type marks code that performs it. -/
def isIOName (name : Name) : Bool :=
  name == `IO || name == `EIO || name == `BaseIO || name.getRoot == `IO

/-- The entry points that may perform input and output, each with its module: the executables'
`main` functions, the end-to-end test's builder, and the writing and reading of objects they call. -/
def ioAllowed : List (Name × Name) :=
  [(`Millipede.Object.Emit, `Millipede.Emit.writeObjectFile),
   (`Millipede.Object.Emit, `Millipede.Emit.readObjectFile),
   (`Millipede.Object.Emit, `Millipede.Emit.executableRights),
   (`Millipede.Object.Emit, `Millipede.Emit.writeExecutableFile),
   (`Millipede.Object.Main, `main),
   (`Millipede.Tests.E2EMain, `main),
   (`Millipede.Tests.E2EMain, `buildInto)]

/-- Whether a module is under `Millipede.Meta`, the elaborator, which the audit exempts. -/
def isElaborator (module : Name) : Bool := (`Millipede.Meta).isPrefixOf module

/-- What every import of the audit shares: the toolchain's library, whose modules are Lean's own,
and the environment extensions a module may add entries to. -/
structure Setting where
  lib : System.FilePath
  /-- the extensions allowed, by their full names as printed (private names hold a number, which
  a name read from text would not) -/
  allowed : Std.HashSet String

/-- An imported environment with the set of its modules that are Lean's own. -/
structure Imported where
  env : Environment
  own : Std.HashSet Name
  setting : Setting
  /-- whether a constant's type mentions input and output, for the constants looked up so far -/
  ioTypes : IO.Ref (Std.HashMap Name Bool)

/-- The modules of an environment that are Lean's own: those whose `.olean` lies in the
toolchain's library. -/
def toolchainModules (env : Environment) (lib : System.FilePath) : IO (Std.HashSet Name) := do
  let libDir := lib.toString ++ "/"
  let mut own : Std.HashSet Name := {}
  for module in env.header.moduleNames do
    if libDir.isPrefixOf (← findOLean module).toString then own := own.insert module
  return own

/-- The module a constant was declared in. -/
def Imported.moduleOf (imported : Imported) (name : Name) : Option Name := do
  let index ← imported.env.getModuleIdxFor? name
  imported.env.header.moduleNames[index.toNat]?

/-- Whether a constant is the elaborator's: declared in a module of Lean's own under `Lean` or
`Lake`. -/
def Imported.isElaboratorConst (imported : Imported) (name : Name) : Bool :=
  match imported.moduleOf name with
  | some module => imported.own.contains module && (module.getRoot == `Lean || module.getRoot == `Lake)
  | none => false

/-- The parts of Lean's own namespace that `Init` declares and that the library's definitions may
mention: the lemmas and certificates that `grind` leaves in a definition's termination proof
(`Lean.Grind`), the balanced trees (`Lean.RArray`) that its proofs by reflection index atoms with,
and the order theory of the monotone fixpoints that `vcgen` states a loop's specification with
(`Lean.Order`). A constant under these is exempt only when it is not itself syntax and its type
mentions no syntax (`Imported.isSyntaxConst`), so the notation and tactic syntax `Init` declares
under them stay refused. -/
def leanLogicPrefixes : List Name := [`Lean.Grind, `Lean.RArray, `Lean.Order]

/-- Whether a name is of the syntax machinery: any name under `Lean` outside `leanLogicPrefixes`.
This holds of every namespace of syntax trees, names, macros, quotations, parser descriptions,
parsers and unexpanders that `Init` declares, by default rather than by a list of them (the
spelled list this file once held besides, of `Lean.Syntax`, `Lean.Name`, `Lean.Macro` and the
others, was all under `Lean` and outside `leanLogicPrefixes`, so it decided nothing; it was removed
because the scanners rightly refuse those names in the code of a file outside Millipede/Meta/). -/
def isSyntaxName (name : Name) : Bool :=
  name.getRoot == `Lean && !leanLogicPrefixes.any (·.isPrefixOf name)

/-- Whether a constant is part of the machinery of syntax, macros and parsers that Lean's own
modules outside the elaborator, `Init` and `Std`, declare (`Lean.Macro`, `Lean.Syntax.node`,
`Lean.ParserDescr`, `Lean.mkIdent`, …): a constant of such a module that is under `Lean`, unless it
lies in `leanLogicPrefixes` and neither it nor its type is of the syntax machinery, and any other
constant of such a module whose type mentions the syntax machinery (`autoParam`, which runs a
`Lean.Syntax` as a tactic, a notation's `ParserDescr` …). A macro, a syntax declaration and notation
are definitions of such types, `local` ones included, which leave no entry in an extension, and the
tactic of a binder's default `:= by …` is a definition of type `Lean.Syntax`. -/
def Imported.isSyntaxConst (imported : Imported) (name : Name) : Bool :=
  let own := match imported.moduleOf name with
    | some module => imported.own.contains module
    | none => false
  let typeSyntax := match imported.env.find? name with
    | some info => info.type.getUsedConstants.any isSyntaxName
    | none => true
  own && (name.getRoot == `Lean || typeSyntax) &&
    !(leanLogicPrefixes.any (·.isPrefixOf name) && !typeSyntax)

/-- Whether the type of a constant mentions input and output. -/
def Imported.hasIOType (imported : Imported) (name : Name) : IO Bool := do
  if let some known := (← imported.ioTypes.get)[name]? then return known
  let result := match imported.env.find? name with
    | some info => info.type.getUsedConstants.any isIOName
    | none => false
  imported.ioTypes.modify (·.insert name result)
  return result

/-- The value of a definition or an opaque constant, which runs when it is evaluated. A theorem's
proof never runs. -/
def runValue? : ConstantInfo → Option Expr
  | .defnInfo info => some info.value
  | .opaqueInfo info => some info.value
  | _ => none

/-- Whether a mention of a constant could be a finding: it is the elaborator's, a constant of input
and output, or one whose type mentions input and output. -/
def Imported.isSuspect (imported : Imported) (name : Name) : IO Bool := do
  return imported.isElaboratorConst name || imported.isSyntaxConst name || isIOName name ||
    (← imported.hasIOType name)

/-- The constants that the types of a module's constants, and the values of its definitions,
mention, each once. The loops are folds of compiled functions, so the interpreter that runs this
file does not step through every mention. -/
def usedConstants (constants : Array ConstantInfo) : Std.HashSet Name :=
  constants.foldl (init := {}) fun used info =>
    let used := info.type.getUsedConstants.foldl Std.HashSet.insert used
    match runValue? info with
    | some value => value.getUsedConstants.foldl Std.HashSet.insert used
    | none => used

/-- The class and the type of a constant whose type is `Millipede.Linear T` or `Millipede.Data T`
under any binders, with `T` a constant applied to arguments: an instance that gives `T` its
linearity or its layout, which only the module that defines `T` may declare. -/
def millipedeInstance? (info : ConstantInfo) : Option (Name × Name) := do
  let body := info.type.getForallBody
  let cls ← [`Millipede.Linear, `Millipede.Data].find? (body.isAppOfArity · 1)
  let ty ← body.appArg!.getAppFn.constName?
  return (cls, ty)

/-- The findings about one constant of the audited module `module`. The mentions in its type and
value are read when `readUses` holds, which the caller sets whenever any constant its module
mentions is suspect; otherwise none of them can be a finding. -/
def Imported.constant (imported : Imported) (module : Name) (readUses : Bool)
    (info : ConstantInfo) : IO (Array String) := do
  let env := imported.env
  let name := info.name
  let mut found : Array String := #[]
  if info.isUnsafe then found := found.push s!"{name} is unsafe"
  if let some (cls, ty) := millipedeInstance? info then
    unless imported.moduleOf ty == some module do
      found := found.push s!"{name} is an instance of {cls} for {ty}, a type that another module defines"
  if readUses then
    let typeUses := info.type.getUsedConstants
    let uses := typeUses ++ ((runValue? info).map (·.getUsedConstants)).getD #[]
    for used in uses do
      if imported.isElaboratorConst used then
        found := found.push s!"{name} mentions {used}, a part of the elaborator"
      else if imported.isSyntaxConst used then
        found := found.push s!"{name} mentions {used}, a part of the machinery of macros and parsers"
    unless ioAllowed.contains (module, privateToUserName name) do
      if typeUses.any isIOName then
        found := found.push s!"{name} has a type that performs input and output"
      for used in uses do
        if ← imported.hasIOType used then
          found := found.push s!"{name} mentions {used}, which performs input and output"
  if (getInitFnNameFor? env name).isSome || isIOUnitInitFn env name then
    found := found.push s!"{name} is run when its module is loaded"
  if isExtern env name then found := found.push s!"{name} is implemented outside Lean"
  if (Compiler.implementedByAttr.getParam? env name).isSome then
    found := found.push s!"{name} is implemented by other code"
  if (getExportNameFor? env name).isSome then found := found.push s!"{name} is exported to C"
  return found

/-- The findings about the audited module of index `index`. -/
def Imported.module (imported : Imported) (index : Nat) : IO (Array String) := do
  let env := imported.env
  let module := env.header.moduleNames[index]!
  let some data := env.header.moduleData[index]? | return #[s!"{module}: no data"]
  let mut found : Array String := #[]
  for entry in data.imports do
    if imported.own.contains entry.module &&
        !(entry.module.getRoot == `Init || entry.module.getRoot == `Std) then
      found := found.push s!"imports {entry.module}, a part of the elaborator"
  for (extension, entries) in data.entries do
    if !entries.isEmpty && !imported.setting.allowed.contains extension.toString then
      found := found.push s!"adds {entries.size} entries to the extension {extension}"
  let moduleIdx : ModuleIdx := index
  for ext in [regularInitAttr.ext, builtinInitAttr.ext] do
    unless (ext.getModuleEntries env moduleIdx).isEmpty &&
        (ext.getModuleIREntries env moduleIdx).isEmpty do
      found := found.push s!"runs code when it is loaded"
  let mut readUses := false
  for used in (usedConstants data.constants).toArray do
    if ← imported.isSuspect used then
      readUses := true
      break
  for info in data.constants do
    found := found ++ (← imported.constant module readUses info)
  return found.map (s!"{module}: " ++ ·)

/-- The module an import failed at, from the message of the failure. -/
def failedAt (message : String) : Option Name :=
  match message.splitOn " " with
  | "import" :: module :: "failed," :: _ => some module.toName
  | _ => none

/-- The modules audited so far and the findings. -/
structure Progress where
  done : Std.HashSet Name := {}
  found : Array String := #[]

/-- Import a group of modules and audit those of its modules not audited yet, then the modules put
off. A module that the failure of an import names is put off; a group that fails otherwise is split
in two, and a single module that does not import is a finding. -/
partial def auditGroups (setting : Setting) (progress : Progress) (group later : Array Name) :
    IO Progress := do
  if group.isEmpty then
    return ← if later.isEmpty then pure progress else auditGroups setting progress later #[]
  match ← (importModules (group.map fun module => { module }) {}).toBaseIO with
  | .ok env =>
    let imported : Imported :=
      { env, own := ← toolchainModules env setting.lib, setting, ioTypes := ← IO.mkRef {} }
    let mut progress := progress
    for h : index in [0:env.header.moduleNames.size] do
      let module := env.header.moduleNames[index]
      if progress.done.contains module || imported.own.contains module || isElaborator module then
        continue
      progress := { done := progress.done.insert module,
                    found := progress.found ++ (← imported.module index) }
    auditGroups setting progress later #[]
  | .error error =>
    if group.size == 1 then
      return { progress with found := progress.found.push s!"{group[0]!}: does not import: {error}" }
    match failedAt (toString error) with
    | some module =>
      if group.contains module then
        return ← auditGroups setting progress (group.erase module) (later.push module)
      auditGroups setting progress (group.extract 0 (group.size / 2))
        (later ++ group.extract (group.size / 2) group.size)
    | none =>
      auditGroups setting progress (group.extract 0 (group.size / 2))
        (later ++ group.extract (group.size / 2) group.size)

/-- Audit the modules named and those they import, with the extensions allowed read from standard
input, and print the findings. -/
def run (modules : List String) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let stdin ← IO.getStdin
  let mut allowed : Std.HashSet String := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let entry := line.trimAscii.toString
    unless entry.isEmpty || entry.startsWith "#" do allowed := allowed.insert entry
  let progress ← auditGroups { lib := sysroot / "lib" / "lean", allowed } {}
    (modules.toArray.map String.toName) #[]
  for line in progress.found do IO.println s!"CODE {line}"
  IO.println s!"code audit: {progress.done.size} modules audited, {progress.found.size} findings"
  return if progress.found.isEmpty && !progress.done.isEmpty then 0 else 1

end CodeAudit

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => listClaims; return 0
  | "--audit-code" :: modules => CodeAudit.run modules
  | _ => IO.eprintln "usage: Statements.lean [--audit-code MODULE...]"; return 2
