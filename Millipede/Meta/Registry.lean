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
functions alone.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean
open Millipede.Core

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
  /-- whether the function calls an extern, directly or through its callees; such a function
  has no normal form, because its meaning depends on the world -/
  effectful : Bool := false
  /-- whether the function is marked `inline`, so that its module's interface publishes its
  body -/
  inline : Bool := false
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
  deriving Inhabited

/-- The extension of declaration records, of this module's functions and of every imported
module's. -/
initialize declExt : SimplePersistentEnvExtension FnDecl (NameMap FnDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m info => m.insert info.name info
    addImportedFn := fun mods =>
      mods.foldl (fun m es => es.foldl (fun m info => m.insert info.name info) m) {}
  }

/-- The extension of local records, of the current module's functions only. It exports nothing,
so no importer sees a body through it. -/
initialize localExt : SimplePersistentEnvExtension LocalFn (NameMap LocalFn) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m info => m.insert info.name info
    addImportedFn := fun _ => {}
    exportEntriesFnEx? := some fun _ _ _ => .uniform #[]
  }

/-- The extension of contract records: each theorem that `mp def` or `mp prove` made of a
function, `f.spec`, `f.safe`, `f.contract`, `f.denote_eq` or `f.cost_le`, with the function. It is
published, so an importer knows which theorems about a function are its contract. A theorem made
any other way is not recorded, whatever its name, and no proof of a Millipede function may use
it. -/
initialize contractExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (thm, fn) => m.insert thm fn
    addImportedFn := fun mods =>
      mods.foldl (fun m es => es.foldl (fun m (thm, fn) => m.insert thm fn) m) {}
  }

/-- Record the theorem `thm` as a contract theorem of the function `fn`. -/
def recordContract (env : Environment) (thm fn : Name) : Environment :=
  contractExt.addEntry env (thm, fn)

/-- The function of which `mp def` or `mp prove` made the theorem `thm`, if it did. -/
def contractFn? (env : Environment) (thm : Name) : Option Name :=
  (contractExt.getState env).find? thm

/-- The declaration record of the Millipede function `name`, if there is one. -/
def findFn? (env : Environment) (name : Name) : Option FnDecl :=
  (declExt.getState env).find? name

/-- The declaration record of the Millipede function with symbol `sym`, if there is one. -/
def findSym? (env : Environment) (sym : String) : Option FnDecl :=
  ((declExt.getState env).toList.find? (·.2.sym == sym)).map (·.2)

/-- What Core calls for a function: an extern's C function or system call, or the function's
symbol. -/
def FnDecl.callee (info : FnDecl) : Callee := info.extern?.getD (.fn info.sym)

/-- Add the records of a function of the current module. -/
def addLocalFn (env : Environment) (info : LocalFn) : Environment :=
  localExt.addEntry (declExt.addEntry env info.toFnDecl) info

/-- The local record of the current module's function `name`, if there is one. -/
def findLocal? (env : Environment) (name : Name) : Option LocalFn :=
  (localExt.getState env).find? name

/-- The local records of the current module's functions, in order of definition. Only the last
record of a function counts, because `mp prove` adds a new record when it proves a
specification. -/
def moduleFns (env : Environment) : List LocalFn :=
  let names := ((localExt.getEntries env).reverse.map (·.name)).eraseDups
  names.filterMap (findLocal? env)

end Millipede.Meta
