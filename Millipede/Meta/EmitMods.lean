module

public import Lean
public import Millipede.Meta.Emit
public import Millipede.Top.ModUnit
public meta import Millipede.Meta.Emit
public meta import Millipede.Top.ModUnit

@[expose] public meta section

/-!
# `#mp_emit_mods`

`#mp_emit_mods p "dir"` writes the build units of a program with a proof of its safety to the
directory `dir`, one file `NAME.mpb` for each module and the list `modules.txt` of the files in the
order of compilation, which `lake exe mpc --build` reads. It refuses a program without `p.safe` as
`#mp_compile` does, naming the missing theorem, and a program proved safe only for 32-bit sizes
because x64 Linux has 64-bit sizes. The modules are the sources that `#mp_mod_srcs`
declares for `p`, which the command declares first when they are missing. A program without a
library of named functions, and every program under `set_option mp.emit.oneModule true`, is one
module named `main` that holds every function, as `Mod.buildOne` compiles it. Each module declares the C
functions that the program calls. The front runs on each module with the Core passes that the
options `mp.opt.<pass>` leave on, and a module that `Mod.build` refuses before reading other
modules' signatures is refused here, writing nothing.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

register_option mp.emit.oneModule : Bool := {
  defValue := false
  descr := "`#mp_emit_mods` writes the program as one module that holds every function, the build \
    unit that `Mod.buildOne` compiles" }

/-- `#mp_emit_mods p "dir"` writes the build units of a program with a proof of its safety, as the
module doc describes. -/
syntax (name := mpEmitMods) "#mp_emit_mods " ident ppSpace str : command

@[command_elab mpEmitMods] def elabMpEmitMods : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let out := stx[2].isStrLit?.getD ""
  -- the safety check of `#mp_compile`, and the library of a program that has none yet
  let (p, thm, hasLib) ← liftTermElabM do
    let p ← realizeGlobalConstNoOverloadWithInfo id
    withoutExporting (addLibOf p)
    let _ ← withRef id (mkEntry p p.toString "")
    let env ← getEnv
    let thm := [p ++ `safe, p ++ `safe64, p ++ `safe32].find? env.contains |>.getD (p ++ `safe)
    if thm == p ++ `safe32 then
      throwErrorAt id "refused: `{p}` is proved safe only for 32-bit sizes, as `{thm}`, and \
        x64-linux has 64-bit sizes"
    pure (p, thm, env.contains (p ++ `compLib) && !mp.emit.oneModule.get (← getOptions))
  if hasLib && !(← getEnv).contains (p ++ `modSrcs) then
    elabCommand (← `(#mp_mod_srcs $(mkIdent p)))
  liftTermElabM do
    let env ← getEnv
    let desc := ((← findDocString? env p).getD "").splitOn "\n" |>.head!
    let P := Lean.mkConst p
    let (ms, thms) ← if hasLib then
        pure (Lean.mkConst (p ++ `modSrcs), [thm.toString, (p ++ `modSrcs_resolved).toString])
      else
        pure (← mkListLit (Lean.mkConst ``ModSrc)
          [mkApp2 (Lean.mkConst ``ModUnit.oneSrc) (toExpr "main") P],
          [thm.toString])
    let o := mkApp (Lean.mkConst ``emitOptions) (mkApp3 (Lean.mkConst ``Opt.Config.mk)
      (toExpr Opt.Config.all.rounds) (toExpr (optOn (← getOptions))) (toExpr ([] : List String)))
    let e := mkAppN (Lean.mkConst ``ModUnit.writeAll)
      #[o, toExpr out, P, ms, toExpr (p.toString, desc), toExpr thms]
    match ← (← evalEmit e : IO _) with
    | .ok n => logInfo m!"wrote {n} build units to {out}; safety: `{thm}`"
    | .error err => throwError "compile refused `{p}`: {err}"

end Millipede.Meta
