module

public import Millipede.Meta.Ir

/-!
# The records of Millipede functions

Every `mp def` and `mp extern` makes two records of its function. The declaration record,
`FnDecl`, is what a caller needs: the function's signature, the names and types of its
parameters, its declared cost, and whether it calls the world. It is published, so a module that
imports the function's module reads it, and it holds no body. The local record, `LocalFn`, adds
the function's Core term and the state of its proofs, and it is kept by the module that defines
the function and never reaches an importer.

A module therefore sees the functions of the modules it imports only through their declaration
records and the statements of their contracts, and `moduleFns` lists the current module's own
functions alone. The records of a private function, whose name is private to its module, are not
published to an importer at all, only to a file that sees the module's private part.

The meta code of any module can add a record of any kind, so a record of a function counts only
when it comes from the module that defines the function, the one that defines the constant
`f.sig`, which `mp def` and `mp extern` make. An importer drops every other record.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean
open Millipede.Core

/-- What a function's callers check of its capabilities, which neither the compile nor the
proofs read: the capability parameters and result, which the elaborator erases before the Core
signature and the normal form, and for an extern whether a caller must hold a capability of each
of its classes. This is data. -/
structure CapSig where
  /-- the capability parameters, each with its position among all the parameters as written -/
  params : List (Nat × Name × MTy) := []
  /-- the result as written, when it is a capability, which the Core signature gives as `Unit` -/
  result : Option MTy := none
  /-- for an extern, whether a caller must hold a capability of each of its classes -/
  gated : Bool := false
  deriving Inhabited

/-- The per-field label tree of a parameter or result, when it is a structure with per-field
labels: a node's own constant label and label variables, and one tree per field. -/
inductive LabelSigTree where
  /-- a leaf label -/
  | leaf (c : Option Expr) (vars : List Nat)
  /-- a structure node with its own label and one tree per field -/
  | node (c : Option Expr) (vars : List Nat) (fields : List LabelSigTree)
  deriving Inhabited

/-- The labels of a function's parameters and result, which callers' checks read and nothing
after the elaborator does. A label is a constant part joined with some of the function's label
variables. The constant part is the join of the constant labels written in the type, reduced, or
`none` when it is the least label. This is data. -/
structure LabelSig where
  /-- the constant part of the label of each parameter as a caller writes it, capabilities
  included, in order -/
  params : List (Option Expr) := []
  /-- the constant part of the label of the result -/
  result : Option Expr := none
  /-- whether the body was checked in constant-time mode -/
  constantTime : Bool := false
  /-- the names of the function's label variables; variable `k` is the `k`th -/
  vars : List Name := []
  /-- the label variables each parameter's label joins, by index into `vars`, in the order of
  `params` -/
  paramVars : List (List Nat) := []
  /-- the label variables the result's label joins -/
  resultVars : List Nat := []
  /-- whether the label check walked the body, which it does when the function, its `let`s or its
  callees name a label -/
  checked : Bool := false
  /-- whether the body uses `declassify` or `endorse` -/
  releases : Bool := false
  /-- the Lean type of the labels, when the function names any -/
  lattice : Option Expr := none
  /-- per-field label trees of the parameters, when any parameter is a struct with per-field
  labels -/
  paramTrees : List (Option LabelSigTree) := []
  /-- per-field label tree of the result, when it is a struct with per-field labels -/
  resultTree : Option LabelSigTree := none
  /-- whether the function uses per-field struct labels -/
  perField : Bool := false
  deriving Inhabited

/-- The declaration record of a Millipede function or extern: what a caller's check, its normal
form and its proofs read of the function. This is data, published to importing modules, and it
holds no body. -/
structure FnDecl where
  /-- the Lean name of the function, which is also the name of its normal form -/
  name : Name
  /-- the symbol under which the function is compiled -/
  sym : String
  /-- the parameters, with their names and types -/
  params : List (Name × MTy)
  /-- the result type -/
  result : MTy
  /-- the Core signature -/
  sig : Sig
  /-- whether the function has an `ensures` clause; without one its contract promises nothing -/
  hasEnsures : Bool
  /-- the declared bound on the instructions of one call -/
  costBound : Nat := 0
  /-- for an extern, what Core calls: a C function or a system call -/
  extern? : Option Callee := none
  /-- for a C function, the instructions of one call that its `cost` clause declares, which is
  trusted -/
  declaredCost? : Option Nat := none
  /-- for a C function, the stack bytes besides its return address that its `stack` clause
  declares, which is trusted -/
  declaredStack? : Option Nat := none
  /-- the function's effect set, the classes of the externs it calls directly or through its
  callees, which is empty exactly when it calls none; for an extern, its classes -/
  effects : List Name := []
  /-- the capability parameters and result, which the Core signature leaves out -/
  caps : CapSig := {}
  /-- the labels of the parameters and result, which the Core signature leaves out -/
  labels : LabelSig := {}
  /-- the event budgets, each class with the most events of it that one call appends, declared or
  inferred; none when a callee has none, and unused for an extern -/
  budgets? : Option (List (String × Nat)) := some []
  /-- whether the function is marked `inline`, so that its module's interface publishes its
  body -/
  inline : Bool := false
  /-- the parameters of a generic function, each with the name of its Lean variable, in order;
  empty for a function that is not generic -/
  generic : List (Name × Core.GenericParam) := []
  /-- the bound on the instructions of one call of an instance of a generic function, a linear
  function in the named quantities of `Core.Generic.quantity` -/
  genericCost : Core.LinExpr := { const := 0, terms := [] }
  /-- for an accessor, an `inline` function whose published inline body is the place it names:
  the place over the parameters, in which parameter `k` is the variable with unique id `k`, and
  whether the accessor has a `requires` clause, which each use then tests -/
  accessor? : Option (Pl × Bool) := none
  /-- whether the function writes a frozen field of a place it is lent, directly or through a
  callee, which only `init` and the functions it calls may do -/
  writesFrozen : Bool := false
  /-- whether the function is marked `atomic`, so that its postcondition says that an `err`
  leaves each exclusive parameter as it was, which a caller's check of atomicity reads -/
  atomic : Bool := false
  deriving Inhabited

/-- Whether the function calls an extern, directly or through its callees; such a function has
no normal form unless it states a trace contract, because its meaning depends on the world. -/
def FnDecl.effectful (info : FnDecl) : Bool :=
  !info.effects.isEmpty

/-- The parameters as a caller writes them, the capabilities among them. -/
def FnDecl.surfaceParams (info : FnDecl) : List (Name × MTy) :=
  info.caps.params.foldl (fun ps (k, x, ty) => ps.insertIdx k (x, ty)) info.params

/-- The result as a caller sees it, which may be a capability. -/
def FnDecl.surfaceResult (info : FnDecl) : MTy :=
  info.caps.result.getD info.result

/-- An argument of an instance as the checks see it. -/
inductive MArg where
  /-- the type given for a type parameter -/
  | type (ty : MTy)
  /-- the number given for a size parameter -/
  | size (n : Nat)
  deriving BEq, Inhabited

/-- The Core form of an argument. -/
def MArg.core : MArg → GenericArg
  | .type ty => .type ty.core
  | .size n => .size n

/-- A call of an instance of a generic function, as the caller's statements cite it: the generic
function, the instance its compile calls, and the arguments as the checks see them, from which
the statements name the instance's Lean types. This is data. -/
structure InstanceCall where
  /-- the Lean name of the generic function -/
  fn : Name
  /-- the instance, under the generic function's symbol -/
  request : Core.Instance
  /-- the arguments, one for each parameter, in order -/
  args : List MArg
  deriving Inhabited

/-- The local record of a function of the current module: its declaration, its Core term and the
state of its proofs. This is data, kept by the defining module only. -/
structure LocalFn extends FnDecl where
  /-- the function as Core -/
  body : Core.Fn
  /-- the Millipede functions the body calls -/
  callees : List Name
  /-- whether `f.safe` and `f.contract` are proved, so the function may be compiled -/
  proved : Bool
  /-- the generated theorems not proved yet, among `spec`, `denote_eq`, `safe` and `contract` -/
  openClaims : List Name := []
  /-- whether the normal form tests a `requires` clause, which a function that is not generic and
  has one does -/
  hasRequires : Bool := false
  /-- the instances of generic functions the body calls -/
  instances : List Core.Instance := []
  /-- the calls of those instances, one for each instance, with the arguments as the checks see
  them -/
  instanceCalls : List InstanceCall := []
  /-- whether `mp def` schedules a `keeps` theorem for this function -/
  hasKeeps : Bool := false
  deriving Inhabited

/-- Whether the constant `n` is defined by the imported module `m`. -/
def definedIn (env : Environment) (m n : Name) : Bool :=
  match env.getModuleIdxFor? n, env.getModuleIdx? m with
  | some i, some j => i.toNat == j.toNat
  | _, _ => false

/-- Register an extension as `registerSimplePersistentEnvExtension` does, whose state keeps an
imported entry only when `owns env m entry` holds of the module `m` that the entry comes from.
`descr.addImportedFn` gives the initial state only. An entry of which `hidden` holds, the record
of a private function, is exported only to a file that sees the module's private part, so it is
no part of the module's public part, which an importer reads and Lake hashes. -/
def registerOwnedExtension {α σ : Type} [Inhabited σ]
    (descr : SimplePersistentEnvExtensionDescr α σ) (owns : Environment → Name → α → Bool)
    (hidden : α → Bool := fun _ => false) : IO (SimplePersistentEnvExtension α σ) :=
  registerPersistentEnvExtension
    { name := descr.name
      mkInitial := pure ([], descr.addImportedFn #[])
      addImportedFn := fun mods => do
        let env := (← read).env
        let names := env.header.moduleNames
        let owned :=
          mods.zipIdx.foldl (init := descr.addImportedFn #[]) fun s (es, i) =>
            es.foldl (init := s) fun s e => if owns env names[i]! e then descr.addEntryFn s e else s
        pure ([], owned)
      addEntryFn := fun (entries, s) e => (e :: entries, descr.addEntryFn s e)
      exportEntriesFnEx := fun env s =>
        match descr.exportEntriesFnEx? with
        | some fn => fn env s.2 s.1.reverse
        | none =>
          let all := s.1.reverse.toArray
          let shown := all.filter (!hidden ·)
          { exported := shown, server := shown, «private» := all }
      asyncMode := descr.asyncMode }

/-- The extension of declaration records, of this module's functions and of every imported
module's. A record of a function other than an extern is under the function's own symbol. -/
initialize declExt : SimplePersistentEnvExtension FnDecl (NameMap FnDecl) ←
  registerOwnedExtension
      { addEntryFn := fun m info => m.insert info.name info
        addImportedFn := fun _ => {} }
      (fun env m info =>
        definedIn env m (info.name ++ `sig) &&
          (info.extern?.isSome || info.sym == toString info.name))
      (isPrivateName ·.name)

/-- Whether the current environment is inside an async proof snapshot, which reads `localExt`
and `contractExt` without blocking on unrelated proof tasks. -/
initialize inAsyncProofExt : EnvExtension Bool ←
  registerEnvExtension (pure false) (asyncMode := .local)

/-- The function whose async proof snapshot is currently running, or `.anonymous` when none or
when `mp prove` may read theorems proved by the preceding `mp def`. -/
initialize currentAsyncOwnerExt : EnvExtension Name ←
  registerEnvExtension (pure .anonymous) (asyncMode := .local)

/-- Theorems and auxiliary private lemmas proved by an asynchronous `mp def` or `mp prove` task,
in unified topological dependency order, ready to commit into a caller's worker environment or
onto the main environment. This is data. -/
structure PendingProofs where
  /-- New theorem and auxiliary private constants created by the proof task, in topological
  dependency order so every constant appears after all new constants it references. -/
  consts : Array ConstantInfo := #[]
  /-- Contract theorem entries `(thm, fn)` to record in `contractExt`. -/
  contracts : Array (Name × Name) := #[]
  /-- Final `(proved, openClaims)` status recorded by `proveCore` for the owning function. -/
  status? : Option (Bool × List Name) := none
  deriving Inhabited

/-- Pending async proof tasks keyed by function name, yielding the `PendingProofs` of theorems
that succeeded so later callers, `mp prove`, or `#check` can install them cleanly. -/
initialize pendingProofsExt : EnvExtension (NameMap (Task PendingProofs)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- The extension of local records, of the current module's functions only. It is written only on
the main thread by `addLocalFn` and exports nothing, so reading it never blocks on async proof
snapshots and no importer sees a body through it. -/
initialize localExt : SimplePersistentEnvExtension LocalFn (NameMap LocalFn) ←
  registerSimplePersistentEnvExtension
      { addEntryFn := fun m info => m.insert info.name info
        addImportedFn := fun _ => {}
        exportEntriesFnEx? := some fun _ _ _ => .uniform #[]
        asyncMode := .local }

/-- Proof completion status `(fn, proved, openClaims)` updated inside async proof snapshots and
merged synchronously at `mp unit` and `#mp_open`. -/
initialize proofStatusExt :
  SimplePersistentEnvExtension (Name × Bool × List Name) (NameMap (Bool × List Name)) ←
  registerSimplePersistentEnvExtension
      { addEntryFn := fun m (name, proved, openClaims) => m.insert name (proved, openClaims)
        addImportedFn := fun _ => {}
        exportEntriesFnEx? := some fun _ _ _ => .uniform #[]
        asyncMode := .sync }

/-- The extension of contract records: each theorem that `mp def` or `mp prove` made of a
function, `f.spec`, `f.safe`, `f.contract`, `f.denote_eq` or `f.cost_le`, with the function. It is
published, so an importer knows which theorems about a function are its contract. A theorem made
any other way is not recorded, whatever its name, and no proof of a Millipede function may use
it. -/
initialize contractExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerOwnedExtension
      { addEntryFn := fun m (thm, fn) => m.insert thm fn
        addImportedFn := fun _ => {}
        asyncMode := .sync }
      (fun env m (thm, fn) => definedIn env m thm && definedIn env m (fn ++ `sig))
      (isPrivateName ·.1)

/-- Record the theorem `thm` as a contract theorem of the function `fn`. -/
def recordContract (env : Environment) (thm fn : Name) : Environment :=
  contractExt.addEntry env (thm, fn)

/-- The function of which `mp def` or `mp prove` made the theorem `thm`, if it did. -/
def contractFn? (env : Environment) (thm : Name) : Option Name :=
  match (contractExt.getState (asyncMode := .local) env).find? thm with
  | some fn => some fn
  | none =>
    if !inAsyncProofExt.getState env then (contractExt.getState (asyncMode := .sync) env).find? thm
    else
      let owner := currentAsyncOwnerExt.getState env
      if
          (owner == .anonymous || thm.getPrefix != owner) &&
            ((env.setExporting false).findAsync? thm).isSome then
        (contractExt.getState (asyncMode := .sync) env).find? thm
      else none

/-- The declaration record of the Millipede function `name`, if there is one. -/
def findFn? (env : Environment) (name : Name) : Option FnDecl :=
  (declExt.getState env).find? name

/-- Whether the function `fn` calls an extern, directly or through a callee, so that a call of it
changes the world. -/
def isEffectful (fn : Name) : MetaM Bool :=
  return (findFn? (← getEnv) fn).any (·.effectful)

/-- The declaration record of the Millipede function with symbol `sym`, if there is one. An
extern is never taken for it, even one that declares the same symbol, and the record must be the
function's own: its symbol is its name, which the import of records checks against the module
that defines the function. -/
def findSym? (env : Environment) (sym : String) : Option FnDecl :=
  ((declExt.getState env).toList.find? fun (name, info) =>
        info.extern?.isNone && info.sym == sym && toString name == sym).map
    (·.2)

/-- The record of the C function with symbol `sym` that an `mp extern c` declared, in this module
or an import. -/
def findCSym? (env : Environment) (sym : String) : Option FnDecl :=
  ((declExt.getState env).toList.find? fun (_, info) => info.extern? == some (.externC sym)).map
    (·.2)

/-- What Core calls for a function: an extern's C function or system call, or the function's
symbol. -/
def FnDecl.callee (info : FnDecl) : Callee :=
  info.extern?.getD (.fn info.sym)

/-- Add the records of a function of the current module. -/
def addLocalFn (env : Environment) (info : LocalFn) : Environment :=
  localExt.addEntry (declExt.addEntry env info.toFnDecl) info

/-- Update the proof status of a function of the current module in `proofStatusExt`, which is safe
in async proof snapshots and never causes main-thread reads of `localExt` to block. -/
def updateLocalFn (env : Environment) (info : LocalFn) : Environment :=
  proofStatusExt.addEntry env (info.name, info.proved, info.openClaims)

/-- The local record of the current module's function `name`, if there is one. -/
def findLocal? (env : Environment) (name : Name) : Option LocalFn :=
  (localExt.getState (asyncMode := .local) env).find? name

/-- The local records of the current module's functions, in order of definition. This reads only
main-thread-registered records and never blocks on pending async proof snapshots. -/
def moduleFns (env : Environment) : List LocalFn :=
  let names := ((localExt.getEntries (asyncMode := .local) env).reverse.map (·.name)).eraseDups
  names.filterMap (findLocal? env)

/-- The local records of the current module's functions with their proof status overlaid from
`proofStatusExt`. Call only after flushing pending async proofs (such as at `mp unit` or
`#mp_open`). -/
def moduleFnsWithStatus (env : Environment) : List LocalFn :=
  let status := proofStatusExt.getState (asyncMode := .sync) env
  (moduleFns env).map fun info =>
    match status.find? info.name with
    | some (proved, openClaims) =>
      { info with
        proved, openClaims }
    | none => info

/-- The name of the Core term `f.core` of the function `f` defined in the module `m`, which is
private to that module, so that no importer can name it or evaluate it. -/
def coreNameIn (m : Name) (name : Name) : Name :=
  mkPrivateNameCore m (privateToUserName name ++ `core)

/-- The name of the Core term `f.core` of the current module's function `f`. -/
def coreName (env : Environment) (name : Name) : Name :=
  coreNameIn env.mainModule name

/-- The hygienic part of the name of the private definition that holds the body of `name` in the
module `m`, which no source text can write. -/
def hiddenShortIn (m : Name) (name : Name) : Name :=
  addMacroScope m (.mkSimple s!"{name.getString!}_body") 1

/-- The name of the private definition that holds the body of `name` in the module `m`, the normal
form `f` or the Core term `f.core`, of which `name` is an alias. -/
def hiddenNameIn (m : Name) (name : Name) : Name :=
  let name := privateToUserName name
  mkPrivateNameCore m (name.getPrefix ++ hiddenShortIn m name)

/-- The same in the current module. -/
def hiddenName (env : Environment) (name : Name) : Name :=
  hiddenNameIn env.mainModule name

/-- The module that defines the function `name`: the one that defines `name.sig`, or the current
one. -/
def fnModule (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? (name ++ `sig) with
  | some i => env.header.modules[i.toNat]!.module
  | none => env.mainModule

/-- The constants that hold the function `f`'s bodies: its Core term and its normal form, each with
the definition that holds it, whichever of them exist, named after the module that defines `f`.
The answer depends only on which constants the environment holds, not on any field of the record,
so rewriting the record cannot unseal a body. -/
def bodyConsts (env : Environment) (info : FnDecl) : List Name :=
  let m := fnModule env info.name
  let core := coreNameIn m info.name
  [core, hiddenNameIn m core, info.name, hiddenNameIn m info.name].filter env.contains

/-- Whether `c` comes from a module of Lean itself, which no Millipede function precedes. -/
def isLeanConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => [`Init, `Std, `Lean].contains (env.header.modules[idx.toNat]!).module.getRoot
  | none => false

/-- The name of the generated opaque field setter for `field` on structure `decl`. -/
def structSetterName (decl field : Name) : Name :=
  decl ++ Name.mkSimple s!"set_{field}"

/-- If `setterName` is a generated field setter on `structName` (`T.set_<f>`), return `f`. -/
def parseSetterName? (structName setterName : Name) : Option Name := do
  guard (structName.isPrefixOf setterName)
  let .str .anonymous s := setterName.replacePrefix structName .anonymous | none
  guard (s.startsWith "set_")
  some (Name.mkSimple (s.drop 4).toString)

end Millipede.Meta
