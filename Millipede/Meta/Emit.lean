module

public import Lean
public import Millipede.Meta.EntryCheck
public import Millipede.Meta.EmitMods
public import Millipede.Meta.Program
public import Millipede.Meta.Audit
public import Millipede.Top.Modules
public import Millipede.Top.ModPlan
public meta import Millipede.Meta.EntryCheck
public meta import Millipede.Meta.EmitMods
public meta import Millipede.Meta.Program
public meta import Millipede.Meta.Audit
public meta import Millipede.Top.Modules
public meta import Millipede.Top.ModPlan

@[expose] public meta section

/-!
# `#mp_emit_modules`

The command refuses a program without a proof of its safety `p.safe` by the check of a driver
entry, `mkEntry`.

`#mp_emit_modules p "dir"` writes the program's module units to the directory `dir`, one file for
each Lean module that declares a function of the program and one for the program's own module, with
the list `modules.txt` of the modules in the order of compilation. A function belongs to the module
that declares it, and a function of the table named `n$…` or `n#h`, an instance or one of several
lowerings of `n`, to the module of `n`. A unit holds, besides the functions the program calls, every
closed `mp def` of its module whose parameters are values and whose obligations are proved, so that
a program that starts to call one does not change the unit. The program's `init` is left out unless
a function calls it. `scripts/check/modules.sh` compiles the units with `mpc --module`, each against the
signature files of the modules it calls into, and links the objects with `mpc --link`. It refuses a
program without `p.safe` and names the missing theorem. It writes the units of each target that module compilation supports to a
directory named by the target, and they hold the program after the Core passes at that target's cost
model.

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
