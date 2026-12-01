module

public import Lean
public import Millipede.Meta.Program
public import Millipede.Meta.Audit
public import Millipede.Top.Driver
public import Millipede.Top.Sound
public import Millipede.Top.Modules
public meta import Millipede.Meta.Program
public meta import Millipede.Meta.Audit
public meta import Millipede.Top.Driver
public meta import Millipede.Top.Sound
public meta import Millipede.Top.Modules

@[expose] public meta section

/-!
# `#mp_compile`, `#mp_emit` and `mp_entry%`

The driver refuses to compile a program without a proof of its safety `p.safe`.

`#mp_compile p "out"` compiles the program `p` for x64 Linux when `p` has a proof `p.safe : p.Safe`,
and writes the executable file `out` and the ledger `out.ledger.txt`, as `lake exe mpc` does. It is
a command that can be used in any file and from `lake env lean FILE`. With a third argument, as in
`#mp_compile p "out" "arm64-linux"`, it compiles for the target of that name, which may also be
`"x64-windows"`, `"arm64-macos"` or `"rv64-linux"`, and an unknown name is refused before anything
is written. A program proved safe only for one width of a size, by `p.safe64` or `p.safe32`, is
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
  let known := targets.zip [``x64Linux, ``arm64Linux, ``x64Windows, ``arm64MacOS, ``rv64Linux]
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

end Millipede.Meta
