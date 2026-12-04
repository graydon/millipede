module

public import Lean
public import Millipede.Meta.Program
public import Millipede.Meta.Audit
public import Millipede.Top.Driver
public import Millipede.Top.Sound
public import Millipede.Top.Modules
public import Millipede.Top.ModPlan
public meta import Millipede.Meta.Program
public meta import Millipede.Meta.Audit
public meta import Millipede.Top.Driver
public meta import Millipede.Top.Sound
public meta import Millipede.Top.Modules
public meta import Millipede.Top.ModPlan

@[expose] public meta section

/-!
# `#mp_compile`, `#mp_emit` and `mp_entry%`

The driver refuses to compile a program without a proof of its safety `p.safe`.

`#mp_compile p "out"` compiles the program `p` for x64 Linux when `p` has a proof `p.safe : p.Safe`,
and writes the executable file `out` and the ledger `out.ledger.txt`, as `lake exe mpc` does. It is
a command that can be used in any file and from `lake env lean FILE`. With a third argument, as in
`#mp_compile p "out" "x64-linux"`, it compiles for the target of that name, and an unknown name is
refused before anything is written. A program proved safe only for one width of a size, by `p.safe64` or `p.safe32`, is
compiled only for targets of that width, and for another target the refusal names the chain of
`requires` that narrows it. Without `p.safe` it refuses and names the missing theorem, and for an
`mp program` also the obligations of `init` and `step` or the invariant goals that are open.
`set_option mp.opt.<pass> false`, for the passes `inline`, `fold`, `dce` and `strength`, switches a
Core pass off. Every pass is on by default.

`#mp_emit p "file"` runs the frontend on a program with a proof `p.safe` and writes its unit file
for every target, which `lake exe mpc file -o out` compiles to the bytes and the ledger that
`#mp_compile p "out"` writes. A third argument names the one target to write the unit for. It
refuses a program without `p.safe` as `#mp_compile` does, and it refuses, writing nothing, a
program that the frontend refuses for a target. The options `mp.opt.<pass>` act as for
`#mp_compile`, and the unit holds the program optimised by the passes left on and by
each shorter prefix of them, which are the fallbacks the backend tries.

`#mp_emit_modules p "dir"` writes the program's module units to the directory `dir`, one file for
each Lean module that declares a function of the program and one for the program's own module, with
the list `modules.txt` of the modules in the order of compilation. A function belongs to the module
that declares it, and a function of the table named `n$…` or `n#h`, an instance or one of several
lowerings of `n`, to the module of `n`. A unit holds, besides the functions the program calls, every
closed `mp def` of its module whose parameters are values and whose obligations are proved, so that
a program that starts to call one does not change the unit. The program's `init` is left out unless
a function calls it. `scripts/check/modules.sh` compiles the units with `mpc --module`, each against the
signature files of the modules it calls into, and links the objects with `mpc --link`. It refuses a
program as `#mp_emit` does. It writes the units of each target that module compilation supports to a
directory named by the target, and they hold the program after the Core passes at that target's cost
model.

`#mp_mod_srcs p` declares the source of each module of the program `p`, one for each Lean module
that declares a function of the program's library, and proves that the sources fit together. A
function belongs to the module that declares it, and an instance `g$…` to the module of `g`. A
module imports the functions of other modules that its functions call, and the module of `p`
imports those that `init` and `step` call too. A module exports its functions that another module
calls, and the module of `p` holds the root program and comes last, after the other modules in
the order of their calls. The command declares `p.modSrc.M` for module `M`, the list `p.modSrcs`
of them and the theorem `p.modSrcs_resolved : Mod.Resolved p p.modSrcs`, which the kernel checks
from the plans `p.modPlans`. When `mp program` proved the library's functions built
(`p.lib_built`), it also proves `p.modSrcs_built : Mod.Built p.modSrcs`, and otherwise its message
says that a type is not built. Each source records, for each of its functions and imports, the
declaration it was built from with a hash of its type and value. The command refuses a program
without a library, modules that call one another in a cycle and a call into the module of `p`
from another module.

`mp_entry% "name" "description" p` is the driver's entry of `Examples.registry` for `p`, with the
same refusal. It holds `p.safe` and the program's table of named functions. `mp program` makes the
table of a program without generic parameters, and the entry makes it for a program constant that
has none, such as an instance of a generic `mp program`.

The kernel checks the proof when the entry is built. `p.safe` must have the type `p.Safe`, and
its axioms must pass the classifier of `#audit`, so a `p.safe` that is incomplete, or has
elaboration errors so that Lean adds it with `sorryAx`, or depends on a user axiom is refused
with the axiom named. `Entry.mk` itself cannot see axioms, so an `Entry` written by hand is
checked only by `#audit`.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

register_option mp.selftest.instancesInModule : Bool := {
  defValue := false
  descr := "test only: `#mp_emit_modules` keeps every instance of a generic function in its \
    module's unit, a seeded bug that scripts/check/modules-check.sh --selftest catches" }

register_option mp.selftest.noPrivateCopies : Bool := {
  defValue := false
  descr := "test only: `#mp_emit_modules` gives no module a private copy of a function of another \
    module, a seeded bug that scripts/check/modules-check.sh --selftest catches" }

register_option mp.opt.inline : Bool := {
  defValue := true, descr := "`#mp_compile` runs the Core pass `inline` (Millipede/Opt/Rules.lean)" }
register_option mp.opt.fold : Bool := {
  defValue := true, descr := "`#mp_compile` runs the Core pass `fold` (Millipede/Opt/Rules.lean)" }
register_option mp.opt.dce : Bool := {
  defValue := true, descr := "`#mp_compile` runs the Core pass `dce` (Millipede/Opt/Rules.lean)" }
register_option mp.opt.strength : Bool := {
  defValue := true, descr := "`#mp_compile` runs the Core pass `strength` (Millipede/Opt/Rules.lean)" }

/-- The options of `#mp_compile`: every field at its default but the Core passes. -/
def emitOptions (opt : Opt.Config) : Compile.Options := { opt }

/-- The Core passes the options `mp.opt.<pass>` leave on. -/
def optOn (o : Options) : List String :=
  [("inline", mp.opt.inline.get o), ("fold", mp.opt.fold.get o), ("dce", mp.opt.dce.get o),
    ("strength", mp.opt.strength.get o)].filterMap fun (n, b) => if b then some n else none

/-- Why `p.safe` does not exist for an `mp program`, naming the missing obligations or invariant
goals. It is empty for another program. -/
def safeMissingWhy (p : Name) : MetaM String := do
  let env ← getEnv
  let some (.defnInfo pv) := env.find? p | return ""
  let #[_, initE, stepE] := pv.value.getAppArgs | return ""
  let some fi ← try some <$> fnOfExp initE catch _ => pure none | return ""
  let some fs ← try some <$> fnOfExp stepE catch _ => pure none | return ""
  let mut missing : Array String := #[]
  for f in [fi, fs] do
    unless env.contains (f.declName ++ `safe) do missing := missing.push s!"`{f.declName}.safe`"
  for g in [`inv_init, `inv_step] do
    if env.contains (p ++ (if g == `inv_init then `InvInitGoal else `InvStepGoal)) &&
        !env.contains (p ++ g) then
      missing := missing.push s!"`{p ++ g}`"
  if missing.isEmpty then return ""
  return s!" Missing: {", ".intercalate missing.toList} (see the messages at their definitions; \
    prove each with `mp prove`)."

unsafe def evalNamesUnsafe (e : Expr) : TermElabM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String)) e

@[implemented_by evalNamesUnsafe]
opaque evalNames (e : Expr) : TermElabM (List String)

/-- The entry `mk nl` of program `p`, where `nl` are the callees that the Core inliner leaves
called: each function the program reaches that a function of another module calls and that is not
declared `inline`. A function belongs to the module that declares it, an instance `g$…` to the
module of `g`, and the program's `init` and `step` to the program's module. -/
def withNoInline (p : Name) (mk : List String → Expr) : TermElabM Expr := do
  let env ← getEnv
  let P := Lean.mkConst p
  let names ← evalNames (mkApp (mkConst ``Opt.reachedNames) P)
  let mods := names.map fun n => (n, (Audit.declModule env (siteBase n).toName).toString)
  let inls := names.filter fun n => match lookupEntry env (siteBase n).toName with
    | some (.fn i) => i.isInline
    | _ => false
  let top := (Audit.declModule env p).toString
  let nl ← evalNames (mkAppN (mkConst ``Opt.noInlineOf)
    #[P, mkApp2 (mkConst ``Mod.modOfList) (toExpr mods) (toExpr top), toExpr top,
      mkApp (mkConst ``Mod.inList) (toExpr inls)])
  return mk nl

/-- The driver's entry for the program `p`, type-checked: `Entry.mk name desc p [32, 64] _ "p.safe"
"" lib` for a program with `p.safe`, and the entry at the one width `b` of a program with only
`p.safe32` or `p.safe64`, whose `narrow` is the chain of `requires` that narrows it. It is an
error naming the missing theorem when none of them is proved. -/
def mkEntry (p : Name) (name desc : String) : TermElabM Expr := do
  let env ← getEnv
  let some ci := env.find? p | throwError "unknown constant `{p}`"
  unless ci.type.isConstOf ``Program do
    throwError "`{p}` is not a program (`mp program`, or a constant of type `Program`)"
  let thm := [p ++ `safe, p ++ `safe64, p ++ `safe32].find? env.contains |>.getD (p ++ `safe)
  unless env.contains thm do
    throwError "refused: `{thm}` is not proved. `compile_sound` needs `{p}.Safe`, so an image of \
      `{p}` would carry no guarantee.{← safeMissingWhy p}"
  let (widths, safe, narrow) ← if thm == p ++ `safe then
      pure (Lean.mkConst ``Entry.allWidths, ← mkAppM ``Entry.safe_all #[Lean.mkConst thm], "")
    else
      let b : Nat := if thm == p ++ `safe64 then 64 else 32
      -- The seeded bug `width-both` records both widths for a program proved at one.
      let ws := if ← doMutant "width-both" then Lean.mkConst ``Entry.allWidths else toExpr [b]
      pure (ws, mkAppN (Lean.mkConst ``Entry.safe_one) #[Lean.mkConst p, toExpr b, Lean.mkConst thm],
        ← narrowOf p)
  -- The library of an `mp program`'s named functions, with which the frontend lowers each once.
  let libTy := mkApp (mkConst ``Compile.Lib) (mkConst p)
  let lib ← if env.contains (p ++ `compLib) then
      mkAppOptM ``Option.some #[libTy, mkConst (p ++ `compLib)]
    else mkAppOptM ``Option.none #[libTy]
  let mk := fun (nl : List String) => mkAppN (mkConst ``Entry.mk) #[toExpr name, toExpr desc,
    mkConst p, widths, safe, toExpr thm.toString, toExpr narrow, lib, toExpr nl]
  let e ← withNoInline p mk
  try check e catch _ =>
    throwError "refused: `{thm}` is not a proof of `{p}.Safe` at the widths of the entry"
  let bad ← Audit.rejectedAxioms thm
  unless bad.isEmpty do
    let why := if bad.contains ``sorryAx then " (`sorryAx`: an incomplete proof, or one with \
      elaboration errors)" else ""
    throwError "refused: `{thm}` depends on {bad.toList}{why}, axioms `#audit` rejects; the \
      ledger would claim a safety proof that does not exist"
  return e

/-- Builds the library of the program constant `p` when it has none, as for an instance of a
generic `mp program`, from the value of `p` with the instance's arguments substituted. -/
def addLibOf (p : Name) : TermElabM Unit := do
  if (← getEnv).contains (p ++ `compLib) then return
  let some ci := (← getEnv).find? p | return
  unless ci.type.isConstOf ``Program do return
  let v ← whnf (mkConst p (ci.levelParams.map mkLevelParam))
  unless v.isAppOfArity ``Program.mk 3 do return
  addProgramLib p v.appFn!.appArg! v.appArg!

/-- `mp_entry% "name" "description" p` builds a driver entry, as the module doc describes. -/
syntax (name := mpEntry) "mp_entry% " str ppSpace str ppSpace ident : term

@[term_elab mpEntry] def elabMpEntry : TermElab := fun stx _ => do
  let p ← realizeGlobalConstNoOverloadWithInfo stx[3]
  -- The library of a program that has none, such as an instance of a generic `mp program`, is
  -- built from the functions' closures as `mp program` builds it.
  withoutExporting (addLibOf p)
  mkEntry p (stx[1].isStrLit?.getD "") (stx[2].isStrLit?.getD "")

unsafe def evalEmitUnsafe (e : Expr) : TermElabM (IO (Except String Nat)) :=
  evalExpr (IO (Except String Nat)) (mkApp (mkConst ``IO) (mkApp2 (mkConst ``Except [0, 0])
    (mkConst ``String) (mkConst ``Nat))) e

@[implemented_by evalEmitUnsafe]
opaque evalEmit (e : Expr) : TermElabM (IO (Except String Nat))

/-- `#mp_compile p "out"` compiles a program with a proof of its safety, as the module doc
describes. -/
syntax (name := mpCompile) "#mp_compile " ident ppSpace str (ppSpace str)? : command

/-- `#mp_emit p "file"` writes the unit file of a program with a proof of its safety, as the module
doc describes. -/
syntax (name := mpEmit) "#mp_emit " ident ppSpace str (ppSpace str)? : command

/-- What `#mp_compile` and `#mp_emit` elaborate from `p "out" "T"?`: the program's name, the output
path, the driver entry, the targets as terms (the named one, or every target when the name is
absent) and the options. -/
def emitArgs (stx : Syntax) (all : Bool) : TermElabM (Name × String × Expr × List Expr × Expr) := do
  let p ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let out := stx[2].isStrLit?.getD ""
  let tname := if stx[3].isNone then none else stx[3][0].isStrLit?
  let known := targets.zip [``x64Linux, ``arm64Linux]
  let ts ← match tname with
    | none => pure (if all then known.map (·.2) else [``x64Linux])
    | some n => match known.find? (·.1.name == n) with
      | some tc => pure [tc.2]
      | none => throwErrorAt stx[3] "unknown target '{n}' (known: \
          {", ".intercalate (targets.map (·.name))})"
  let desc := ((← findDocString? (← getEnv) p).getD "").splitOn "\n" |>.head!
  addLibOf p
  let e ← withRef stx[1] (mkEntry p p.toString desc)
  let opt := mkApp3 (mkConst ``Opt.Config.mk) (toExpr Opt.Config.all.rounds)
    (toExpr (optOn (← getOptions))) (toExpr ([] : List String))
  let o := mkApp (mkConst ``emitOptions) opt
  return (p, out, e, ts.map mkConst, o)

@[command_elab mpCompile] def elabMpCompile : CommandElab := fun stx => liftTermElabM do
  let (p, out, e, ts, o) ← emitArgs stx false
  let t := ts.headD (mkConst ``x64Linux)
  match ← (← evalEmit (mkApp4 (mkConst ``Entry.emit) e (toExpr out) t o) : IO _) with
  | .ok n => logInfo m!"wrote {out} ({n} bytes) and {out}.ledger.txt; safety: `{p ++ `safe}`"
  | .error err => throwError "compile refused `{p}`: {err}"

@[command_elab mpEmit] def elabMpEmit : CommandElab := fun stx => liftTermElabM do
  let (p, out, e, ts, o) ← emitArgs stx true
  let tl ← mkListLit (mkConst ``Target) ts
  match ← (← evalEmit (mkApp4 (mkConst ``Entry.writeUnit) e (toExpr out) tl o) : IO _) with
  | .ok n => logInfo m!"wrote the unit file {out} ({n} bytes); safety: `{p ++ `safe}`"
  | .error err => throwError "compile refused `{p}`: {err}"

/-- `#mp_emit_modules p "dir"` writes the module units of a program with a proof of its safety,
as the module doc describes. -/
syntax (name := mpEmitModules) "#mp_emit_modules " ident ppSpace str : command

/-- The functions of the modules `mods` that a module unit holds besides those the program calls:
every closed `mp def` declared in one of them with value parameters only and a proof of its
obligations, as `FnDef` terms, except the program's `init` when no function calls it, which
would be dead code. `called` are the table names of the functions the program calls. -/
def moduleExtras (mods : List Name) (init? : Option Name) (called : List String) :
    MetaM (List Expr) := do
  let env ← getEnv
  let mut out : Array Expr := #[]
  for (n, en) in (registry.getState env).toList do
    let .fn i := en | continue
    unless i.nGen == 0 && !i.isRef && i.hasSafe do continue
    unless mods.contains (Audit.declModule env n) do continue
    if init? == some n && !called.any (siteBase · == n.toString) then continue
    let expName := n ++ `exp
    let some ci := env.find? expName | continue
    let ty ← whnf ci.type
    unless ty.isAppOfArity ``Exp 3 do continue
    let args := ty.getAppArgs
    out := out.push (mkAppN (mkConst ``FnDef.mk) #[toExpr n.toString, args[1]!, args[2]!,
      mkConst expName])
  return out.toList

@[command_elab mpEmitModules] def elabMpEmitModules : CommandElab := fun stx => liftTermElabM do
  let p ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let out := stx[2].isStrLit?.getD ""
  let desc := ((← findDocString? (← getEnv) p).getD "").splitOn "\n" |>.head!
  let e ← withRef stx[1] (mkEntry p p.toString desc)
  let env ← getEnv
  let baseName := fun (n : String) => (siteBase n).toName
  let top := Audit.declModule env p
  let names ← evalNames (mkApp2 (mkConst ``Entry.tableNames) e (← mkListLit (mkConst ``FnDef) []))
  let init? ← match env.find? p with
    | some (.defnInfo pv) =>
      match pv.value.getAppArgs with
      | #[_, initE, _] => try (fun f => some f.declName) <$> fnOfExp initE catch _ => pure none
      | _ => pure none
    | _ => pure none
  let modsUsed := (names.map fun n => Audit.declModule env (baseName n)).eraseDups ++ [top]
  let extras ← mkListLit (mkConst ``FnDef) (← moduleExtras modsUsed init? names)
  let names ← evalNames (mkApp2 (mkConst ``Entry.tableNames) e extras)
  let mods := names.map fun n => (n, (Audit.declModule env (baseName n)).toString)
  -- The seeded bug `mp.selftest.instancesInModule` keeps every instance in its module's unit.
  let separate := !mp.selftest.instancesInModule.get (← getOptions)
  -- The seeded bug `mp.selftest.noPrivateCopies` leaves every call pointing into the defining module.
  let copies := !mp.selftest.noPrivateCopies.get (← getOptions)
  match ← (← evalEmit (mkAppN (mkConst ``Entry.writeModules)
      #[e, toExpr mods, toExpr top.toString, toExpr out, extras, toExpr separate, toExpr copies]) : IO _) with
  | .ok n => logInfo m!"wrote {n} module units to {out}; safety: `{p ++ `safe}`"
  | .error err => throwError "compile refused `{p}`: {err}"

unsafe def evalCallGraphUnsafe (e : Expr) : TermElabM Mod.CallGraph :=
  evalExpr Mod.CallGraph (mkConst ``Mod.CallGraph) e

@[implemented_by evalCallGraphUnsafe]
opaque evalCallGraph (e : Expr) : TermElabM Mod.CallGraph

/-- `#mp_mod_srcs p` declares the module sources of program `p` and proves that they fit together,
as the module doc describes. -/
syntax (name := mpModSrcs) "#mp_mod_srcs " ident : command

/-- The declaration that the function of table name `n` was built from: the `mp def` that `n`
names, or whose instance it is. Its hash covers the function's interface, which is its type, its
`requires` on environments `f.req`, the statement of its contract (`f.spec`, or `f.SpecGoal` while
the contract is unproved) and, for an `mp def inline` function, its Core term and normal form. The
body of any other function is left out, so an edit of that body that keeps the interface keeps the
hash and leaves the importers' recorded declarations as they were. The terms are hashed with the
function's own name and the names generated from it replaced by one fixed name, so the hash does not
depend on the name, which the declaration records on its own. -/
def declRefOf (env : Environment) (n : String) : Option Mod.Decl := do
  let d := (siteBase n).toName
  let ci ← env.find? d
  let anon (e : Expr) : UInt64 := hash <| e.replace fun
    | .const m ls => if d.isPrefixOf m then some (.const (m.replacePrefix d `_self) ls) else none
    | _ => none
  let valueOf (m : Name) : UInt64 := ((env.find? m).bind (·.value?)).map anon |>.getD 0
  let typeOf (m : Name) : UInt64 := ((env.find? m).map (anon ·.type)).getD 0
  let contract := if env.contains (d ++ `spec) then typeOf (d ++ `spec) else valueOf (d ++ `SpecGoal)
  let inline := match lookupEntry env d with
    | some (.fn i) => i.isInline
    | _ => false
  let body := if inline then mixHash (valueOf d) (valueOf (d ++ `exp)) else 0
  some { name := d.toString,
         hash := [valueOf (d ++ `req), contract, body].foldl mixHash (anon ci.type) }

/-- The plans of the modules of a program whose library has the call graph `g`, where `modOf` gives
each table name its module and `top` is the module of the program: each module's own functions,
exports and imports as positions in the table, the other modules in the order of their calls and
`top` last. It refuses a cycle and a call into `top` from another module. -/
def modPlans (env : Environment) (g : Mod.CallGraph) (modOf : String → String) (top : String) :
    Except String (List Mod.Plan) := do
  let names := g.fns.map (·.name)
  let idx : Std.HashMap String Nat := names.zipIdx.foldl (fun m (n, k) => m.insert n k) {}
  let mods := (names.map modOf ++ [top]).eraseDups
  let ownOf (m : String) : List Nat := (List.range names.length).filter fun k => modOf names[k]! == m
  let callsOf (m : String) : List String :=
    (ownOf m).flatMap (fun k => ((g.fns[k]?).map (·.calls)).getD []) ++ (if m == top then g.root else [])
  let importsOf (m : String) : List Nat :=
    ((callsOf m).filter (modOf · != m)).filterMap (idx.get? ·) |>.eraseDups |>.mergeSort
  let allImports := mods.flatMap fun m => (importsOf m).map (m, ·)
  if let some (m, k) := allImports.find? fun (_, k) => modOf names[k]! == top then
    throw s!"module {m} calls {names[k]!} of the module of the root program, which exports nothing"
  let deps (m : String) : List String := ((importsOf m).map fun k => modOf names[k]!).eraseDups
  let order ← Mod.order (mods.filter (· != top)) deps
  let declsOf (ks : List Nat) := ks.filterMap fun k => (declRefOf env names[k]!).map (names[k]!, ·)
  pure <| (order ++ [top]).map fun m =>
    { name := m, own := ownOf m, imports := importsOf m, isRoot := m == top,
      exports := (ownOf m).filter fun k => allImports.any (·.2 == k),
      decls := declsOf (ownOf m ++ importsOf m) }

/-- The term of a plan. -/
def planExpr (pl : Mod.Plan) : TermElabM Expr := do
  let declTy := mkApp2 (Lean.mkConst ``Prod [0, 0]) (Lean.mkConst ``String) (Lean.mkConst ``Mod.Decl)
  let decls ← mkListLit declTy (pl.decls.map fun (n, d) =>
    mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) (Lean.mkConst ``String) (Lean.mkConst ``Mod.Decl) (toExpr n)
      (mkApp2 (Lean.mkConst ``Mod.Decl.mk) (toExpr d.name) (toExpr d.hash)))
  pure <| mkAppN (Lean.mkConst ``Mod.Plan.mk) #[toExpr pl.name, toExpr pl.own, toExpr pl.exports,
    toExpr pl.imports, toExpr pl.isRoot, decls]

@[command_elab mpModSrcs] def elabMpModSrcs : CommandElab := fun stx => liftTermElabM do
  let p ← realizeGlobalConstNoOverloadWithInfo stx[1]
  withoutExporting (addLibOf p)
  let env ← getEnv
  let some clo := env.find? (p ++ `lib_closure)
    | throwError "`{p}` has no library of named functions, so its modules have no sources"
  unless env.contains (p ++ `compLib) do
    throwError "`{p}` has no library of named functions, so its modules have no sources"
  let P := Lean.mkConst p
  let lib := Lean.mkConst (p ++ `compLib)
  let T := mkApp2 (Lean.mkConst ``Compile.Lib.T) P lib
  let g ← evalCallGraph (mkApp2 (Lean.mkConst ``Mod.callGraph) P T)
  let top := (Audit.declModule env p).toString
  let modOf := fun (n : String) => (Audit.declModule env (siteBase n).toName).toString
  let plans ← match modPlans env g modOf top with
    | .ok pl => pure pl
    | .error e => throwError "refused `{p}`: {e}"
  -- the length of the table, from the closure that `mp program` proved the library to have
  let some (closTy, lhs, K) := clo.type.eq? | throwError "unexpected `{p}.lib_closure`"
  let n := g.fns.length
  let hn ← withLocalDeclD `K closTy fun x => do
    let fnSigs := closTy.appArg!
    let motive ← mkLambdaFVars #[x] (mkApp2 (Lean.mkConst ``List.length [1]) (Lean.mkConst ``FnDef)
      (mkApp2 (Lean.mkConst ``Closure.table) fnSigs x))
    let h1 := mkApp6 (Lean.mkConst ``congrArg [← getLevel closTy, 1]) closTy (Lean.mkConst ``Nat) lhs K motive (Lean.mkConst (p ++ `lib_closure))
    pure <| mkApp6 (Lean.mkConst ``Eq.trans [1]) (Lean.mkConst ``Nat) (motive.beta #[lhs]) (motive.beta #[K])
      (toExpr n) h1 (mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Nat) (toExpr n))
  -- the plans, one source per module and the proof that they fit together
  let planTy := Lean.mkConst ``Mod.Plan
  let plansName := p ++ `modPlans
  addDef plansName (mkApp (Lean.mkConst ``List [0]) planTy) (← mkListLit planTy (← plans.mapM planExpr))
  addDocStringCore plansName "The plans of the program's modules (generated by `#mp_mod_srcs`)."
  let mut srcs : Array Expr := #[]
  for pl in plans do
    let nm := p ++ `modSrc ++ pl.name.toName
    addDef nm (Lean.mkConst ``ModSrc) (mkApp3 (Lean.mkConst ``Mod.Plan.src) P T (← planExpr pl))
    addDocStringCore nm s!"The source of module `{pl.name}` (generated by `#mp_mod_srcs`)."
    srcs := srcs.push (Lean.mkConst nm)
  let srcsName := p ++ `modSrcs
  addDef srcsName (mkApp (Lean.mkConst ``List [1]) (Lean.mkConst ``ModSrc)) (← mkListLit (Lean.mkConst ``ModSrc) srcs.toList)
  addDocStringCore srcsName "The program's module sources in the order of compilation (generated \
    by `#mp_mod_srcs`)."
  let ok := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let thm := p ++ `modSrcs_resolved
  addThm thm (mkApp2 (Lean.mkConst ``Mod.Resolved) P (Lean.mkConst srcsName))
    (mkAppN (Lean.mkConst ``Mod.Plan.resolved) #[P, lib, Lean.mkConst plansName, toExpr n, hn, ok])
  addDocStringCore thm "The program's module sources fit together (generated by `#mp_mod_srcs`)."
  -- the sources' functions are built when the library's are
  let builtNote ← if env.contains (p ++ `lib_built) then do
      let bthm := p ++ `modSrcs_built
      addThm bthm (mkApp (Lean.mkConst ``Mod.Built) (Lean.mkConst srcsName))
        (mkAppN (Lean.mkConst ``Mod.Plan.built) #[P, lib, Lean.mkConst (p ++ `lib_built),
          Lean.mkConst plansName, toExpr n, hn, ok])
      addDocStringCore bthm "The functions of the program's module sources are built (generated by \
        `#mp_mod_srcs`)."
      pure m!" and `{bthm}`"
    else pure m!"; a function of the library has a type that is not built, so there is no \
      `{p ++ `modSrcs_built}`"
  logInfo m!"declared the sources of {plans.length} modules of `{p}` and `{thm}`{builtNote}"

end Millipede.Meta
