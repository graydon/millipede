module

public import Lean
public meta import Lean.Elab.Do.Basic

/-!
# The syntax extensions `mp` admits

`mp` builds the declarations it generates as syntax and elaborates them, so a macro, an
elaborator or a parser in force where an `mp` command runs could change what it declares and
records: a term `macro_rules` on `(($a).isSome = true)` changes `g.Agrees`, and it changes the
term that `checkGenerated` elaborates to compare with it in the same way. Every `mp` command that
declares or records anything, and `deriving Data`, which generates an instance and a checked
constructor, therefore first refuses to run while such an extension is in force
that does not come from Lean itself (`Init`, `Std`, `Lean`, `Lake`) or from the elaborator
(`Millipede.Meta`): one declared in any other module, one that any other module adds, global or
scoped, one that the current file adds, global, scoped or local, and one that binds a declaration
to a key that neither Lean builds in nor an admitted module makes. The tables read are those of
macros, of term, command, tactic and `do` element elaborators, and of parsers. The scanners refuse
the same in the source (doc/decisions.md, Modularity); this check reads what is in force, however
it was spelled.

What the imports hold is read once per file and kept in an extension of the environment; what is
in force is read at every command.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab

/-- Whether `mp` admits the syntax extensions of the module `mod`: Lean's own and the
elaborator's. -/
def admitsSyntaxOf (mod : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake, `Millipede.Meta].any (·.isPrefixOf mod)

/-- What the imports hold, read once per file: the names of the modules, by index, what the
modules that `mp` does not admit add to the tables, and the bindings that the admitted modules
make, global or scoped, each as its table, its key and its declaration. This is data. -/
structure ImportedSyntax where
  /-- imported module names indexed by module index -/
  modules : Array Name
  /-- diagnostic messages for syntax extensions added by non-admitted imported modules -/
  foreign : Array MessageData
  /-- bindings `(table, key, decl)` contributed by admitted imported modules -/
  bound : Std.HashSet (String × Name × Name)

/-- Where the declaration `n` of a syntax extension comes from, when `mp` does not admit it: a
module that is not Lean's or the elaborator's, or the current file. A name that is no declaration
is one that Lean builds in. -/
def foreignDecl? (env : Environment) (modules : Array Name) (n : Name) : Option MessageData :=
  match env.getModuleIdxFor? n with
  | some i =>
    let mod := modules[i.toNat]!
    if admitsSyntaxOf mod then none else some m!"`{n}`, declared in `{mod}`"
  | none =>
    if (env.setExporting false).contains n then some m!"`{n}`, declared in this file" else none

/-- The data of an entry of a module, global or scoped. -/
def entryData {α : Type} : ScopedEnvExtension.Entry α → α
  | .global a => a
  | .scoped _ a => a

/-- Add to `imp` what the modules hold in the extension `ext`, the table `what`: the modules that
`mp` does not admit and that add to it, and the bindings `binding` reads from the entries of the
admitted ones. -/
def readImported {α β σ : Type} [Inhabited σ] (ext : ScopedEnvExtension α β σ) (what : String)
    (binding : α → Option (Name × Name)) (env : Environment) (imp : ImportedSyntax) :
    ImportedSyntax :=
  Id.run do
    let modules := imp.modules
    let mut imp := imp
    for h : i in [0:modules.size] do
      let mod := modules[i]
      let entries := ext.ext.getModuleEntries env i
      if admitsSyntaxOf mod then
        for e in entries do
          if let some (key, n) := binding (entryData e) then
            imp := { imp with bound := imp.bound.insert (what, key, n) }
      else
        unless entries.isEmpty do
          imp := { imp with foreign := imp.foreign.push m!"the {what} entries that `{mod}` adds" }
    return imp

/-- A keyed table of macros or elaborators, as `mp` reads it. -/
structure KeyedTable where
  /-- what the table holds, as messages name it -/
  what : String
  /-- the bindings in force, each as its key and its declaration -/
  inForce : Environment → Array (Name × Name)
  /-- add what the modules hold in the table to what the imports hold -/
  read : Environment → ImportedSyntax → ImportedSyntax
  /-- whether the current file adds no global or scoped entry -/
  addsNone : Environment → Bool
  /-- whether Lean builds in a binding -/
  builtin : Command.CommandElabM (Name → Name → Bool)

/-- The table of the attribute `attr`. -/
def KeyedTable.of {γ : Type} (attr : KeyedDeclsAttribute γ) (what : String) : KeyedTable where
  what
  inForce env :=
    (attr.ext.getState env).table.fold (init := #[]) fun acc key es =>
      es.foldl (init := acc) fun acc e => acc.push (key, e.declName)
  read := readImported attr.ext what fun o => some (o.key, o.declName)
  addsNone env := (attr.ext.ext.getState env).newEntries.isEmpty
  builtin := do
    let table ← attr.tableRef.get
    return fun key n => (table.findD key []).any (·.declName == n)

/-- The tables of macros and of term, command, tactic and `do` element elaborators. -/
def keyedTables : List KeyedTable :=
  [.of macroAttribute "macro", .of Term.termElabAttribute "term elaborator",
    .of Command.commandElabAttribute "command elaborator",
    .of Tactic.tacticElabAttribute "tactic elaborator",
    .of Do.doElemElabAttribute "do element elaborator"]

/-- Read what the imports hold. -/
def readImportedSyntax (env : Environment) : ImportedSyntax :=
  Id.run do
    let mut imp : ImportedSyntax :=
      { modules := env.header.moduleNames, foreign := #[], bound := {} }
    for table in keyedTables do
      imp := table.read env imp
    readImported Parser.parserExtension "parser"
        (fun
          | .parser cat n _ => some (cat, n)
          | _ => none)
        env imp

/-- What the imports hold, read at the first `mp` command of a file and kept, for the others, in
the environment, which no other file sees. -/
initialize importedSyntaxExt : EnvExtension (Option ImportedSyntax) ←
  registerEnvExtension (pure none)

/-- What the imports hold, read once per file. -/
def importedSyntax : Command.CommandElabM ImportedSyntax := do
  if let some imp := importedSyntaxExt.getState (← getEnv) then
    return imp
  let imp := readImportedSyntax (← getEnv)
  modifyEnv (importedSyntaxExt.setState · (some imp))
  return imp

/-- What is in force that `mp` does not admit: what the imports hold of modules it does not
admit; what this file adds to a table, global or scoped; and each macro, elaborator, syntax
category and parser in force whose declaration it does not admit or whose binding neither Lean
builds in nor an admitted module makes, which a `local` one of this file is. -/
def foreignSyntax : Command.CommandElabM (Array MessageData) := do
  let imp ← importedSyntax
  let env ← getEnv
  let mut out := imp.foreign
  for table in keyedTables do
    let what := table.what
    unless table.addsNone env do
      out := out.push m!"the {what} entries that this file adds"
    let isBuiltin ← table.builtin
    for (key, n) in table.inForce env do
      if let some msg := foreignDecl? env imp.modules n then
        out := out.push m!"a {what} {msg}"
      else
        unless isBuiltin key n || imp.bound.contains (what, key, n) do
          out := out.push m!"a {what} `{n}` bound to `{key}` in this file"
  unless (Parser.parserExtension.ext.getState env).newEntries.isEmpty do
    out := out.push m!"the parser entries that this file adds"
  let builtinParsers ← Parser.builtinParserCategoriesRef.get
  for (cat, info) in (Parser.parserExtension.getState env).categories do
    if let some msg := foreignDecl? env imp.modules info.declName then
      out := out.push m!"a syntax category {msg}"
    for (n, _) in info.kinds do
      if let some msg := foreignDecl? env imp.modules n then
        out := out.push m!"a parser {msg}"
      else
        unless
          (builtinParsers.find? cat).any (·.kinds.contains n) ||
            imp.bound.contains ("parser", cat, n) do
          out := out.push m!"a parser `{n}` added to `{cat}` in this file"
  return out

/-- Refuse the `mp` command `cmd` while a syntax extension that `mp` does not admit is in force,
or while an option of Lean's debugging family is set, such as the one that lets a declaration skip
the kernel's check. The scanners refuse the family's name in every Lean file but in the one line
here that reads it (doc/decisions.md, Modularity). -/
def refuseForeignSyntax (ref : Syntax) (cmd : String) : Command.CommandElabM Unit := do
  let found ← foreignSyntax
  unless found.isEmpty do
    throwErrorAt ref "`{cmd}` is refused: a syntax extension `mp` does not admit is in force, \
      which could change the declarations `mp` generates. Only Lean and `Millipede.Meta` may \
      declare syntax, macros, elaborators or parsers (doc/decisions.md, Modularity):\n\
      {MessageData.joinSep (found.toList.take 10) "\n"}"
  for (n, _) in (← getOptions) do
    if (`debug : Name).isPrefixOf n then
      throwErrorAt ref "`{cmd}` is refused while the option `{n}` is set, which switches off a \
        check of Lean's"

end Millipede.Meta
