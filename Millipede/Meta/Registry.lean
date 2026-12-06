module

public import Millipede.Meta.Ir

/-!
# The registry of Millipede functions

Every `mp def` adds a record of its function to an environment extension, so a later function can
call it and the module's functions can be collected into a `Core.Module`. A record holds what a
caller needs, which is the function's signature, the names of its parameters, the names of the
declarations `mp def` generated for it, and whether its obligations and contract are proved.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean
open Millipede.Core

/-- The record of one Millipede function. This is data, read by callers and by the commands that
build a module. -/
structure FnInfo where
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
  /-- whether `f.safe` and `f.contract` are proved, so the function may be compiled -/
  proved : Bool
  /-- the function as Core -/
  core : Fn
  /-- the Millipede functions the body calls -/
  callees : List Name
  /-- whether the function has an `ensures` clause; without one its contract promises nothing -/
  hasEnsures : Bool
  /-- the declared bound on the instructions of one call -/
  costBound : Nat := 0
  /-- for an extern, what Core calls: a C function or a system call -/
  extern? : Option Callee := none
  /-- whether the function calls an extern, directly or through its callees; such a function
  has no normal form, because its meaning depends on the world -/
  effectful : Bool := false
  /-- the generated theorems not proved yet, among `spec`, `denote_eq`, `safe` and `contract` -/
  openClaims : List Name := []
  deriving Inhabited

/-- The extension that holds the record of every Millipede function, of this module and of the
imports. The current module's records are its entries, newest first. -/
initialize fnExt : SimplePersistentEnvExtension FnInfo (NameMap FnInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m info => m.insert info.name info
    addImportedFn := fun mods => mods.foldl (fun m es => es.foldl (fun m info => m.insert info.name info) m) {}
  }

/-- The record of the Millipede function `name`, if there is one. -/
def findFn? (env : Environment) (name : Name) : Option FnInfo :=
  (fnExt.getState env).find? name

/-- What Core calls for a function: an extern's C function or system call, or the function's
symbol. -/
def FnInfo.callee (info : FnInfo) : Callee := info.extern?.getD (.fn info.sym)

/-- The records of the current module's functions, in order of definition. Only the last record
of a function counts, because `mp prove` adds a new record when it proves a specification. -/
def moduleFns (env : Environment) : List FnInfo :=
  let names := ((fnExt.getEntries env).reverse.map (·.name)).eraseDups
  (names.filterMap (findFn? env)).filter (·.extern?.isNone)

end Millipede.Meta
