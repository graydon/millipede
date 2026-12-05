module

public import Lean
public import Millipede.Meta.Elab.IfaceGen
public import Millipede.Object.ModuleFile
public import Millipede.Top.ModSrcI
public meta import Millipede.Meta.Elab.IfaceGen
public meta import Millipede.Object.ModuleFile
public meta import Millipede.Top.ModSrcI

@[expose] public meta section

/-!
# `#mp_emit_mod`

`#mp_emit_mod "dir"` runs at the end of one Lean module `M`. It writes `dir/M.mpb`, the interface
unit of `M`, and declares `M.modSrcI`, the source of `M` that `Mod.build` compiles.
`#mp_emit_mod "dir" for M` does the same for an imported Lean module `M`.

The interface unit names each function that the module exports and each function of another
module that it calls, each with the declaration it was built from and that declaration's hash. An
export is a function of the module with an interface `f.iface`. An import is a callee of a function
of the module that another module declares, and its entry is read from the public constant
`g.iface` of that module, so the command reads no body of another module. An edit of a body that
keeps the function's type and contract keeps its interface and so the unit's bytes.

The source `M.modSrcI` is a `ModSrcI`. Its library holds the module's own functions, each the term
`f.lexp` that calls by member, placed after the functions it calls, and the instances of generic
functions that they call, which every module that calls an instance compiles for itself. Each
import and each own function is known by its interface `g.iface`, with the split of its result and,
for an own function, the modes of its parameters. A module without a program exports each of its own functions that has an interface. When the module
declares a program with `mp program`, the root calls `init` and then `step` on `&mut root`, each
an own function or an import.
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

unsafe def evalStrUnsafe (e : Expr) : TermElabM String :=
  evalExpr String (Lean.mkConst ``String) e

@[implemented_by evalStrUnsafe]
opaque evalStr (e : Expr) : TermElabM String

/-- The entry of the interface constant `c` (`g.iface`), read from its value: the symbol when it
is a literal, which it is for a function without generic variables, and the declaration. A generic
function's interface is a function of its variables and gives no entry. -/
def ifaceEntryOf (c : Name) : TermElabM (Option IfaceEntry) := do
  let some v := ((← getEnv).find? c).bind (·.value?) | return none
  unless v.isAppOfArity ``IfaceDecl.mk 10 do return none
  let a := v.getAppArgs
  let .lit (.strVal name) := a[0]! | return none
  return some { name, decl := ← evalDecl a[4]! }

/-- The inline body that the interface `g.iface` of a function of another module carries, as the
term's list of callee signatures, the term, and the functions it calls, when each of them is
named by its interface `h.iface` without generic arguments. -/
def ifaceInlineOf (g : Name) : TermElabM (Option (Expr × Expr × List Name)) := do
  let some v := ((← getEnv).find? (g ++ `iface)).bind (·.value?) | return none
  unless v.isAppOfArity ``IfaceDecl.mk 10 do return none
  let ib := v.getAppArgs[9]!
  unless ib.isAppOfArity ``Option.some 2 do return none
  let ib := ib.appArg!
  unless ib.isAppOfArity ``InlineBody.mk 5 do return none
  let a := ib.getAppArgs
  let mut names := []
  let mut l := a[3]!
  while l.isAppOfArity ``List.cons 3 do
    let x := l.getAppArgs[1]!
    unless x.isAppOfArity ``IfaceDecl.name 1 do return none
    let some c := x.appArg!.constName? | return none
    names := names ++ [c.getPrefix]
    l := l.getAppArgs[2]!
  return some (a[2]!, a[4]!, names)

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
      if modOf env g != modOf env f then out := out.push (g ++ `iface)
    K := a[4]!
  return out
where
  /-- The Lean module that declares `n`. -/
  modOf (env : Environment) (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => env.mainModule

/-- The Lean module that declares `n`. -/
def modOf (env : Environment) (n : Name) : Name := importIfacesOf.modOf env n

/-- The functions of Lean module `target` that `mp def` registered without generic variables, in
the order of their names. -/
def ownFnsOf (target : Name) : TermElabM (Array FnInfo) := do
  let env ← getEnv
  let fns := (registry.getState env).foldl (fun acc _ e => match e with
    | .fn i => if i.nGen == 0 && modOf env i.declName == target && env.contains (i.declName ++ `lexp)
        then acc.push i else acc
    | _ => acc) #[]
  return fns.qsort (·.declName.toString < ·.declName.toString)

/-- The interface unit of Lean module `target`. -/
def modIfaceUnit (target : Name) : TermElabM ModIfaceUnit := do
  let env ← getEnv
  -- An interface bound written for a function that the module never defines is an error.
  if target == env.mainModule then
    if let some (f, p) := (ifaceCostExt.getState env).pending.toList.head? then
      throwErrorAt p.bound "mp cost: `{f}` is not defined, so its interface bound is not proved"
  -- the module's own interfaces, in the order of their names
  let own := (← ownFnsOf target).filterMap fun i =>
    if env.contains (i.declName ++ `iface) then some (i.declName ++ `iface) else none
  let exports ← own.filterMapM ifaceEntryOf
  let importNames := (← own.flatMapM fun n => importIfacesOf n.getPrefix).toList.eraseDups
  let imports ← importNames.toArray.filterMapM ifaceEntryOf
  let imports := imports.qsort (·.name < ·.name)
  return { name := target.toString, exports := exports.toList, imports := imports.toList }

/-! ## The module's source -/

/-- A call in a function's term by name: the callee's signature in the term's list of callee
signatures, the rest of that list after it, and the callee's symbol. This is data. -/
structure CalleeRef where
  /-- the callee's signature, as the term's list of callee signatures holds it -/
  sig : Expr
  /-- the list of callee signatures after this one -/
  rest : Expr
  /-- the callee's symbol -/
  sym : String
deriving Inhabited

/-- A function that the module compiles: one of its own functions, or an instance of a generic
function, which every module that calls it compiles for itself. This is data the command computes
with. -/
structure OwnFn where
  /-- the symbol -/
  sym : String
  /-- the function's registry record at the instance's arguments -/
  info : FnInfo
  /-- the calls of `f.lexp`, in the order of its callee signatures -/
  callees : Array CalleeRef
  /-- whether the module exports it, which it does for its own functions with an interface -/
  exported : Bool
deriving Inhabited

/-- A function of another module that the module calls, known by its interface. This is data. -/
structure ImpFn where
  /-- the symbol -/
  sym : String
  /-- the function's registry record -/
  info : FnInfo
deriving Inhabited

/-- The functions that `collectFn` has found: the own functions, each after its callees, and the
imports. This is data. -/
structure SrcCollect where
  /-- the own functions -/
  own : Array OwnFn := #[]
  /-- the imports -/
  imps : Array ImpFn := #[]

/-- The registry record of `g` at the generic arguments `args`. -/
def fnInfoAt (g : Name) (args : Array Expr) : TermElabM FnInfo := do
  let some (.fn i) := lookupEntry (← getEnv) g
    | throwError "#mp_emit_mod: `{g}` is not a function of `mp def`"
  return if i.nGen == 0 then i else i.instantiate args

/-- A call of `g` at `args` is compiled by the module `target` when `g` is one of its functions or
the call is an instance of a generic function. -/
def compiledHere (target g : Name) (args : Array Expr) : TermElabM Bool :=
  return modOf (← getEnv) g == target || !args.isEmpty

/-- Records the import `g` of symbol `sym`, which must have an interface, and the functions its
interface's inline body calls. -/
partial def addImport (sym : String) (g : Name) : StateT SrcCollect TermElabM Unit := do
  if (← get).imps.any (·.sym == sym) then return
  unless (← getEnv).contains (g ++ `iface) do
    throwError "#mp_emit_mod: `{g}` of another module has no interface `{g ++ `iface}`, so no \
      module can call it"
  let info ← fnInfoAt g #[]
  modify fun st => { st with imps := st.imps.push { sym, info } }
  -- an inline body's callees are imports too, so that the module can inline it
  if let some (_, _, callees) ← ifaceInlineOf g then
    for h in callees do addImport h.toString h

/-- Records the function `g` at `args` of symbol `sym` and, before it, the functions of the
module that its term calls, read from its closure `g.closure`. The module is a library, without
a program, when `lib` holds. -/
partial def collectFn (target : Name) (sym : String) (g : Name) (args : Array Expr)
    (lib : Bool) : StateT SrcCollect TermElabM Unit := do
  if (← get).own.any (·.sym == sym) then return
  let env ← getEnv
  let some clo := (env.find? (g ++ `closure)).bind (·.value?)
    | throwError "#mp_emit_mod: `{g}` has no closure `{g ++ `closure}`"
  let mut K := clo.beta args
  let mut callees := #[]
  while K.isAppOf ``Closure.cons do
    let a := K.getAppArgs
    let name ← evalStr a[2]!
    let body := a[3]!
    let some c := body.getAppFn.constName?
      | throwError "#mp_emit_mod: a callee of `{g}` is not a constant"
    let h := c.getPrefix
    if ← compiledHere target h body.getAppArgs then
      collectFn target name h body.getAppArgs lib
    else addImport name h
    callees := callees.push { sig := a[0]!, rest := a[1]!, sym := name }
    K := a[4]!
  let info ← fnInfoAt g args
  -- a library module exports each of its own functions that has an interface
  let exported := lib && args.isEmpty && modOf env g == target && env.contains (g ++ `iface)
  modify fun st => { st with own := st.own.push { sym, info, callees, exported } }

/-- The term of type `List FSig` with elements `es`. -/
def fsigListE (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkApp3 (Lean.mkConst ``List.cons [1]) (Lean.mkConst ``FSig) e acc) fsigNil

/-- The member at position `k` of the list of signatures `es`, as a term of `FMem s (fsigListE es)`. -/
def fmemAt (s : Expr) : List Expr → Nat → Expr
  | _ :: rest, 0 => mkApp2 (Lean.mkConst ``FMem.here) s (fsigListE rest)
  | e :: rest, k + 1 => mkApp4 (Lean.mkConst ``FMem.there) s e (fsigListE rest) (fmemAt s rest k)
  | [], _ => default

/-- The interface `d` of the function of `info` with the split of its result. -/
def convOfDecl (info : FnInfo) (d : Expr) : Expr :=
  let refRet := mkApp2 (Lean.mkConst ``Ty.pair) info.ret.toTy (mkApp (Lean.mkConst ``Ty.tup) (tyList info.psOs.2))
  if info.isRef then
    mkAppN (Lean.mkConst ``IfaceConv.ofRef) #[d, info.ret.toTy, tyList info.psOs.2, ifaceModes info,
      mkApp2 (Lean.mkConst ``Eq.refl [2]) (Lean.mkConst ``Ty) refRet]
  else mkApp (Lean.mkConst ``IfaceConv.ofValue) d

/-- No inline body for an interface of signature `fsig`. -/
def noInlineBody (fsig : Expr) : Expr :=
  mkApp (Lean.mkConst ``Option.none [1]) (mkApp2 (Lean.mkConst ``InlineBody)
    (mkApp (Lean.mkConst ``FSig.params) fsig) (mkApp (Lean.mkConst ``FSig.ret) fsig))

/-- The interface of the function of `info` with the split of its result: `IfaceConv.ofRef` of the
value of its `g.iface`, which `mp def` declares without compiled code, when it takes references,
and `IfaceConv.ofValue` of it otherwise. The inline body names interfaces without compiled code,
and the module carries the bodies it inlines in `ModSrcI.inl`, so the interface leaves it out. -/
def convOf (env : Environment) (info : FnInfo) : Expr :=
  convOfDecl info <| match (env.find? (info.declName ++ `iface)).bind (·.value?) with
    | some v =>
      let d := v.beta info.genArgs
      if d.isAppOfArity ``IfaceDecl.mk 10 then mkAppN d.getAppFn (d.getAppArgs.set! 9 (noInlineBody (d.getArg! 1))) else d
    | none => info.const `iface
/-- The own function of `info`, at member `mem` of signature `sig` of the signatures `ownSigsE`, as
a `MemberI`: its interface, with the reference shape of its signature when it takes references. The
interface takes the member's symbol `name` and signature, which an instance's call sites carry, and
the bounds of a generic function's interface evaluated at the instance. -/
def memberE (ownSigsE name sig mem : Expr) (info : FnInfo) (exported : Bool) : TermElabM Expr := do
  let env ← getEnv
  let some v := (env.find? (info.declName ++ `iface)).bind (·.value?)
    | throwError "`{info.declName}` has no interface `{info.declName ++ `iface}`"
  let d := (← instantiateMVars (v.beta info.genArgs)).headBeta
  unless d.isAppOfArity ``IfaceDecl.mk 10 do throwError "`{info.declName ++ `iface}` is not a literal"
  let a := d.getAppArgs
  let num (e : Expr) : TermElabM Expr := do pure ((← kernelNat? e).map toExpr |>.getD e)
  let bound (e : Expr) : TermElabM Expr := do
    if e.isAppOfArity ``Option.some 2 && e.appArg!.isAppOfArity ``CostExp.const 1 then
      pure (mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``CostExp)
        (mkApp (Lean.mkConst ``CostExp.const) (← num e.appArg!.appArg!)))
    else pure e
  let d := mkAppN (Lean.mkConst ``IfaceDecl.mk) #[name, sig, a[2]!, a[3]!, a[4]!, ← bound a[5]!, ← bound a[6]!,
    ← num a[7]!, ← num a[8]!, noInlineBody sig]
  let refT := mkApp (Lean.mkConst ``RefShape) sig
  let refRet := mkApp2 (Lean.mkConst ``Ty.pair) info.ret.toTy (mkApp (Lean.mkConst ``Ty.tup) (tyList info.psOs.2))
  let ref := if info.isRef then
      mkApp2 (Lean.mkConst ``Option.some [1]) refT (mkAppN (Lean.mkConst ``RefShape.mk)
        #[sig, info.ret.toTy, tyList info.psOs.2, ifaceModes info, mkApp2 (Lean.mkConst ``Eq.refl [2]) (Lean.mkConst ``Ty) refRet])
    else mkApp (Lean.mkConst ``Option.none [1]) refT
  return mkAppN (Lean.mkConst ``MemberI.mk) #[ownSigsE, convOfDecl info d, mem, ref, toExpr exported]

/-- The term of the source `ModSrcI` of Lean module `target`, as the module doc describes, with the
root of the program `prog?` when the module declares one. -/
def modSrcIExpr (target : Name) (prog? : Option Name) : TermElabM Expr := do
  let env ← getEnv
  -- the program's `init`, applied to nothing, and `step`, applied to `&mut root`
  let rootFns ← prog?.mapM fun p => do
    let some v := (env.find? p).bind (·.value?) | throwError "#mp_emit_mod: `{p}` has no value"
    let #[T, initE, stepE] := v.getAppArgs | throwError "#mp_emit_mod: `{p}` is not `Program.mk`"
    if initE.isAppOf ``Exp.callRefB then
      throwError "#mp_emit_mod: the `init` of `{p}` takes references"
    let fnOf (e : Expr) : TermElabM (Name × Array Expr) := do
      let some c := e.getAppFn.constName? | throwError "#mp_emit_mod: a root function of `{p}`"
      pure (c.getPrefix, e.getAppArgs)
    pure (T, ← fnOf initE, ← fnOf stepE.getAppArgs[8]!)
  let symOf (g : Name) (args : Array Expr) : TermElabM String := do evalStr (← siteNameExpr g args)
  -- the functions: the module's own ones and those the root calls, each after its callees
  let go : StateT SrcCollect TermElabM Unit := do
    for i in ← ownFnsOf target do
      collectFn target i.declName.toString i.declName #[] prog?.isNone
    if let some (_, (gi, ai), (gs, as)) := rootFns then
      for (g, args) in [(gi, ai), (gs, as)] do
        let sym ← symOf g args
        if ← compiledHere target g args then collectFn target sym g args prog?.isNone else addImport sym g
  let ((), st) ← go.run {}
  let imps := st.imps.qsort (·.sym < ·.sym)
  let own := st.own
  let n := own.size
  let ownSig (j : Nat) : Expr := ifaceFSig own[j]!.info
  let impSigs := imps.toList.map (ifaceFSig ·.info)
  -- the signatures below own function `j`: the own functions before it, the latest first, then
  -- the imports; a callee's member is its position there
  let below (j : Nat) : List Expr := ((List.range j).reverse.map ownSig) ++ impSigs
  let posAt (j : Nat) (sym : String) : TermElabM Nat := do
    if let some i := own.findIdx? (·.sym == sym) then
      if i < j then return j - 1 - i
    if let some k := imps.findIdx? (·.sym == sym) then return j + k
    throwError "#mp_emit_mod: internal error: the callee {sym} is not placed"
  let impSigsE := fsigListE impSigs
  -- the library, one `FLib.cons` per own function, whose term calls through a renaming
  let mut lib := mkApp (Lean.mkConst ``FLib.nil) impSigsE
  for j in [0:n] do
    let f := own[j]!
    let fs := below j
    let mut ren := mkApp (Lean.mkConst ``FRen.nil) (fsigListE fs)
    for c in f.callees.reverse do
      ren := mkAppN (Lean.mkConst ``FRen.cons)
        #[c.sig, c.rest, fsigListE fs, fmemAt c.sig fs (← posAt j c.sym), ren]
    let delta := match f.callees[0]? with
      | some c => mkApp3 (Lean.mkConst ``List.cons [1]) (Lean.mkConst ``FSig) c.sig c.rest
      | none => fsigNil
    lib := mkAppN (Lean.mkConst ``FLib.cons) #[impSigsE, fsigListE fs, delta, lib, toExpr f.sym,
      ownSig j, ren, f.info.const `lexp]
  let all := below n
  let ownSigsE := fsigListE all
  let tyT := Lean.mkConst ``Ty
  let importsE ← mkListLit (Lean.mkConst ``IfaceConv) (imps.toList.map (convOf env ·.info))
  -- the interface of each own function that has one; the module exports those `collectFn` marked
  let membersE ← mkListLit (mkApp (Lean.mkConst ``MemberI) ownSigsE) <|← 
    ((List.range n).filter (env.contains <| own[·]!.info.declName ++ `iface)).mapM fun j =>
      memberE ownSigsE (toExpr own[j]!.sym) (ownSig j) (fmemAt (ownSig j) all (n - 1 - j)) own[j]!.info own[j]!.exported
  -- the inlined functions: each function, own or imported, whose interface carries an inline
  -- body, with the body's callees among the module's functions
  let posAll (sym : String) : Option Nat :=
    match own.findIdx? (·.sym == sym) with
    | some i => some (n - 1 - i)
    | none => (imps.findIdx? (·.sym == sym)).map (n + ·)
  let mut inl := []
  for (g, pos) in (List.range n).map (fun j => (own[j]!.info.declName, n - 1 - j)) ++
      (List.range imps.size).map (fun k => (imps[k]!.info.declName, n + k)) do
    let some (delta, body, callees) ← ifaceInlineOf g | continue
    let some sigs := fsigListElems delta | continue
    unless sigs.size == callees.length do continue
    let some ren := (sigs.toList.zip callees).zipIdx.foldr (fun ((sig, c), i) acc => do
        mkAppN (Lean.mkConst ``FRen.cons) #[sig, fsigListE (sigs.toList.drop (i + 1)), ownSigsE,
          fmemAt sig all (← posAll c.toString), ← acc])
        (some (mkApp (Lean.mkConst ``FRen.nil) ownSigsE)) | continue
    let sig := all[pos]!
    inl := inl ++ [mkAppN (Lean.mkConst ``InlFn.mk) #[ownSigsE, sig, fmemAt sig all pos,
      mkAppN (Lean.mkConst ``BodyAt.mk) #[ownSigsE, sig, delta, ren, body]]]
  let inlE ← mkListLit (mkApp (Lean.mkConst ``InlFn) ownSigsE) inl
  -- the root: `init` called with no argument, and `step` on `&mut root`
  let rootT := mkApp (Lean.mkConst ``LibRootI) ownSigsE
  let rootE ← match rootFns with
    | none => pure (mkApp (Lean.mkConst ``Option.none [1]) rootT)
    | some (T, (gi, ai), (gs, as)) => do
      let sigI := ifaceFSig (← fnInfoAt gi ai)
      let sigS := ifaceFSig (← fnInfoAt gs as)
      let nilT := mkApp (Lean.mkConst ``List.nil [1]) tyT
      let consT (t l : Expr) : Expr := mkApp3 (Lean.mkConst ``List.cons [1]) tyT t l
      let one := consT T nilT
      let unitT := Lean.mkConst ``Ty.unit
      let initE := mkAppN (Lean.mkConst ``Exp.call) #[ownSigsE, nilT, nilT, T, sigI.getAppArgs[2]!,
        fmemAt sigI all (← posAt n (← symOf gi ai)), mkApp (Lean.mkConst ``Args.nil) nilT]
      let ctx2 := consT unitT one
      let here := mkApp2 (Lean.mkConst ``Mem.here) T nilT
      let rargs := mkAppN (Lean.mkConst ``RArgs.mut) #[one, T, nilT, nilT,
        mkApp3 (Lean.mkConst ``Place.var) one T here, mkApp (Lean.mkConst ``RArgs.nil) one]
      let k := mkApp4 (Lean.mkConst ``Exp.atom) ownSigsE ctx2 T (mkApp3 (Lean.mkConst ``Atom.var) ctx2 T
        (mkApp4 (Lean.mkConst ``Mem.there) T unitT one here))
      let stepE := mkAppN (Lean.mkConst ``Exp.callRef) #[ownSigsE, one, one, one, unitT, T,
        sigS.getAppArgs[2]!, fmemAt sigS all (← posAt n (← symOf gs as)), rargs, k]
      pure (mkApp2 (Lean.mkConst ``Option.some [1]) rootT
        (mkAppN (Lean.mkConst ``LibRootI.mk) #[ownSigsE, T, initE, stepE]))
  -- the C functions that the own bodies call, each once
  let cExtT := mkApp2 (Lean.mkConst ``Prod [0, 0]) (Lean.mkConst ``String) (Lean.mkConst ``CExt)
  let parts ← own.toList.mapM fun f => mkAppM ``Exp.cExts #[f.info.const `lexp]
  let cImportsE ← mkAppM ``List.eraseDups
    #[← mkAppM ``List.flatten #[← mkListLit (mkApp (Lean.mkConst ``List [0]) cExtT) parts]]
  -- the declaration of each exported function and each import
  let declTy := mkApp2 (Lean.mkConst ``Prod [0, 0]) (Lean.mkConst ``String) (Lean.mkConst ``Mod.Decl)
  let declSyms := (own.toList.filter (·.exported)).map (·.sym) ++ imps.toList.map (·.sym)
  let declsE ← mkListLit declTy <| declSyms.filterMap fun s => (ifaceDeclOf env s).map fun d =>
    mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) (Lean.mkConst ``String) (Lean.mkConst ``Mod.Decl) (toExpr s)
      (mkApp2 (Lean.mkConst ``Mod.Decl.mk) (toExpr d.name) (toExpr d.hash))
  return mkAppN (Lean.mkConst ``ModSrcI.mk) #[toExpr target.toString, importsE, ownSigsE, lib,
    membersE, rootE, cImportsE, declsE, inlE]

/-- The program of Lean module `target`, the constant of type `Program` that `mp program` declared
there, if there is one. -/
def progOf (target : Name) : TermElabM (Option Name) := do
  let env ← getEnv
  let isProg (n : Name) (ci : ConstantInfo) : Bool :=
    ci.type.isConstOf ``Program && env.contains (n ++ `wf_eq) && modOf env n == target
  let ps := if target == env.mainModule then
      env.constants.map₂.foldl (fun acc n ci => if isProg n ci then acc.push n else acc) #[]
    else env.constants.map₁.fold (fun acc n ci => if isProg n ci then acc.push n else acc) #[]
  match ps.toList with
  | [] => return none
  | [p] => return some p
  | _ => throwError "#mp_emit_mod: module {target} declares more than one program: {ps}"

/-- Declares `M.modSrcI : ModSrcI`, the source of Lean module `M` that `modSrcIExpr` builds. -/
def declareModSrcI (target : Name) : TermElabM Name := do
  let e ← modSrcIExpr target (← progOf target)
  let n := target ++ `modSrcI
  let fields := #[`name, `imports, `ownSigs, `own, `members, `root, `cImports, `decls, `inl]
  let mut args := #[]
  for (fld, a) in fields.zip e.getAppArgs do
    let fn := n ++ fld
    addDef fn (← inferType a) a (compile := false)
    try compileDecls #[fn] catch ex => logError m!"{fn}: {ex.toMessageData}"
    args := args.push (Lean.mkConst fn)
  addDef n (Lean.mkConst ``ModSrcI) (mkAppN e.getAppFn args) (compile := false)
  compileDecls #[n]
  addDocStringCore n s!"The source of module `{target}`, its own functions over its imports' \
    interfaces (generated by `#mp_emit_mod`)."
  return n

/-- `#mp_emit_mod "dir"` writes the interface unit of this module to `dir/M.mpb` and declares
`M.modSrcI`, and `#mp_emit_mod "dir" for M` does both for the imported Lean module `M`, as the
module doc describes. -/
syntax (name := mpEmitMod) "#mp_emit_mod " str (" for " ident)? : command

@[command_elab mpEmitMod] def elabMpEmitMod : CommandElab := fun stx => liftTermElabM do
  let dir := stx[1].isStrLit?.getD ""
  let env ← getEnv
  let target := if stx[2].getNumArgs == 0 then env.mainModule else stx[2][1].getId
  let u ← modIfaceUnit target
  let path := System.FilePath.mk dir / s!"{u.name}.mpb"
  IO.FS.createDirAll dir
  IO.FS.writeBinFile path (ByteArray.mk u.write.toArray)
  let n ← declareModSrcI target
  logInfo m!"wrote {path}: {u.exports.length} exports, {u.imports.length} imports; declared `{n}`"

/-- `mp_lib_src% p` is the source of the library of program `p`, made by `mp program`, as one module
named `main` that imports and exports nothing: every function of the library is an own member,
known by its interface, and the root calls `init` and `step`. -/
syntax (name := mpLibSrc) "mp_lib_src% " ident : term

/-- The term of the source of the library of program `p` that `mp_lib_src% p` elaborates to:
`ModSrcI.ofLib` of `p.libProg` with the interface of each member of the library `p.lib`, read off
the function whose term `g.lexp` the member holds. -/
def libSrcExpr (p : Name) : TermElabM Expr := do
  let env ← getEnv
  let some lib := (env.find? (p ++ `lib)).bind (·.value?)
    | throwError "mp_lib_src%: `{p}` has no library `{p ++ `lib}` of `mp program`"
  let lp := Lean.mkConst (p ++ `libProg)
  let ownSigsE := mkApp (Lean.mkConst ``LibProgram.fnSigs) lp
  -- the members, the last placed first, each with its signature and the term it holds
  let mut L := lib
  let mut ms : Array (Expr × Expr × Expr) := #[]
  while L.isAppOf ``FLib.cons do
    let a := L.getAppArgs
    ms := ms.push (a[4]!, a[5]!, a[7]!)
    L := a[3]!
  let sigs := ms.toList.map (·.2.1)
  let mut members := #[]
  for h : k in [0:ms.size] do
    let (name, sig, body) := ms[k]
    let some c := body.getAppFn.constName? | throwError "mp_lib_src%: a member of `{p}` is not a constant"
    let info ← fnInfoAt c.getPrefix body.getAppArgs
    members := members.push (← memberE ownSigsE name sig (fmemAt sig sigs k) info false)
  let membersE ← mkListLit (mkApp (Lean.mkConst ``MemberI) ownSigsE) members.toList
  return mkApp3 (Lean.mkConst ``ModSrcI.ofLib) (toExpr "main") lp membersE

@[term_elab mpLibSrc] def elabMpLibSrc : TermElab := fun stx _ => do
  libSrcExpr (← realizeGlobalConstNoOverloadWithInfo stx[1])

end Millipede.Meta
