module

public import Lean
public import Millipede.Meta.Elab.IfaceGen
public import Millipede.Object.ModuleFile
public meta import Millipede.Meta.Elab.IfaceGen
public meta import Millipede.Object.ModuleFile

@[expose] public meta section

/-!
# `#mp_emit_mod`

`#mp_emit_mod "dir"` runs at the end of one Lean module and writes `dir/M.mpb`, the interface unit
of that module `M`. The unit names each function that the module exports and each function of
another module that it calls, each with the declaration it was built from and that declaration's
hash. An export is a function of the module with an interface `f.iface`. An import is a callee of
an export's term `f.lexp` that another module declares, and its entry is read from the public
constant `g.iface` of that module, so the command reads no body of another module. An edit of a
body that keeps the function's type and contract keeps its interface and so the unit's bytes.

The unit holds no compiled code yet: the module's front over its own bodies and its imports'
interfaces is the next step, and then the unit carries the front's result as a build unit does.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- One function of an interface unit: the symbol that call sites name and the declaration it was
built from. This is data. -/
structure IfaceEntry where
  /-- the symbol -/
  name : String
  /-- the declaration and its hash -/
  decl : Mod.Decl
deriving Repr, BEq

/-- The interface unit of one Lean module, which `#mp_emit_mod` writes. This is data. -/
structure ModIfaceUnit where
  /-- the Lean module's name -/
  name : String
  /-- the module's functions that have an interface, by symbol -/
  exports : List IfaceEntry
  /-- the functions of other modules that the exports call, by symbol -/
  imports : List IfaceEntry
deriving Repr, BEq

namespace ModIfaceUnit

open UnitFile ModuleFile

/-- The bytes of one entry. -/
def encEntry (e : IfaceEntry) (r : List UInt8) : List UInt8 :=
  encStr e.name (encStr e.decl.name (encNat e.decl.hash.toNat r))

/-- The bytes of a unit, behind the header of the module files with the tag `I`. -/
def write (u : ModIfaceUnit) : List UInt8 :=
  writeWith 0x49 (fun u r => encStr u.name (encList encEntry u.exports (encList encEntry u.imports r))) u

end ModIfaceUnit

unsafe def evalDeclUnsafe (e : Expr) : TermElabM Mod.Decl :=
  evalExpr Mod.Decl (Lean.mkConst ``Mod.Decl) e

@[implemented_by evalDeclUnsafe]
opaque evalDecl (e : Expr) : TermElabM Mod.Decl

/-- The entry of the interface constant `c` (`g.iface`), read from its value: the symbol when it
is a literal, which it is for a function without generic variables, and the declaration. A generic
function's interface is a function of its variables and gives no entry. -/
def ifaceEntryOf (c : Name) : TermElabM (Option IfaceEntry) := do
  let some v := ((← getEnv).find? c).bind (·.value?) | return none
  unless v.isAppOfArity ``IfaceDecl.mk 9 do return none
  let a := v.getAppArgs
  let .lit (.strVal name) := a[0]! | return none
  return some { name, decl := ← evalDecl a[4]! }

/-- The functions of other modules that the term `f.lexp` of the function `f` calls, as their
interface constants, read from `f.closure`. -/
def importIfacesOf (f : Name) : TermElabM (Array Name) := do
  let env ← getEnv
  let some K := (env.find? (f ++ `closure)).bind (·.value?) | return #[]
  let mut K := K
  while K.isLambda do K := K.bindingBody!
  let mut out := #[]
  while K.isAppOf ``Closure.cons do
    let a := K.getAppArgs
    if let some c := a[3]!.getAppFn.constName? then
      let g := c.getPrefix
      if (env.getModuleIdxFor? g).isSome then out := out.push (g ++ `iface)
    K := a[4]!
  return out

/-- The interface unit of the module being elaborated. -/
def modIfaceUnit : TermElabM ModIfaceUnit := do
  let env ← getEnv
  -- An interface bound written for a function that the module never defines is an error.
  if let some (f, p) := (ifaceCostExt.getState env).pending.toList.head? then
    throwErrorAt p.bound "mp cost: `{f}` is not defined, so its interface bound is not proved"
  -- the module's own interfaces, in the order of their names
  let own := env.constants.map₂.foldl (fun acc n _ =>
    if n.componentsRev.head? == some `iface && (env.find? n.getPrefix).isSome then acc.push n else acc) #[]
  let own := own.qsort (·.toString < ·.toString)
  let exports ← own.filterMapM ifaceEntryOf
  let importNames := (← own.flatMapM fun n => importIfacesOf n.getPrefix).toList.eraseDups
  let imports ← importNames.toArray.filterMapM ifaceEntryOf
  let imports := imports.qsort (·.name < ·.name)
  return { name := (← getMainModule).toString, exports := exports.toList, imports := imports.toList }

/-- `#mp_emit_mod "dir"` writes the interface unit of this module to `dir/M.mpb`, as the module doc
describes. -/
syntax (name := mpEmitMod) "#mp_emit_mod " str : command

@[command_elab mpEmitMod] def elabMpEmitMod : CommandElab := fun stx => liftTermElabM do
  let dir := stx[1].isStrLit?.getD ""
  let u ← modIfaceUnit
  let path := System.FilePath.mk dir / s!"{u.name}.mpb"
  IO.FS.createDirAll dir
  IO.FS.writeBinFile path (ByteArray.mk u.write.toArray)
  logInfo m!"wrote {path}: {u.exports.length} exports, {u.imports.length} imports"

end Millipede.Meta
