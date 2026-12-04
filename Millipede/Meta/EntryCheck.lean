module

public import Lean
public import Millipede.Meta.Program
public import Millipede.Meta.Audit
public import Millipede.Top.Driver
public import Millipede.Top.Modules
public meta import Millipede.Meta.Program
public meta import Millipede.Meta.Audit
public meta import Millipede.Top.Driver
public meta import Millipede.Top.Modules

@[expose] public meta section

/-!
# The safety check of a driver entry, and `mp_entry%`

The driver refuses to compile a program without a proof of its safety `p.safe`, and `mkEntry` is
that check. It builds the driver's entry of a program `p`, which holds the proof and the program's
table of named functions, and refuses the program when the proof is missing, naming the missing
theorem, and for an `mp program` also the obligations of `init` and `step` or the invariant goals
that are open. A program proved safe only for one width of a size, by `p.safe64` or `p.safe32`, gets
an entry at that width, which records the chain of `requires` that narrows it.

The kernel checks the proof when the entry is built. `p.safe` must have the type `p.Safe`, and
its axioms must pass the classifier of `#audit`, so a `p.safe` that is incomplete, or has
elaboration errors so that Lean adds it with `sorryAx`, or depends on a user axiom is refused
with the axiom named. `Entry.mk` itself cannot see axioms, so an `Entry` written by hand is
checked only by `#audit`.

`mp_entry% "name" "description" p` is the driver's entry of `Examples.registry` for `p`, with the
same refusal. `mp program` makes the table of a program without generic parameters, and the entry
makes it for a program constant that has none, such as an instance of a generic `mp program`.

`set_option mp.opt.<pass> false`, for the passes `inline`, `fold`, `dce` and `strength`, switches a
Core pass off in the commands that compile or emit a program. Every pass is on by default.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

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
    throwError "refused: `{thm}` is not proved. the soundness theorems need `{p}.Safe`, so an image of \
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

end Millipede.Meta
