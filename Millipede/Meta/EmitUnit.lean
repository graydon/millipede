module

public import Lean
public import Millipede.Meta.EntryCheck
public import Millipede.Top.ModUnit
public meta import Millipede.Meta.EntryCheck
public meta import Millipede.Top.ModUnit

@[expose] public meta section

/-!
# `#mp_emit_unit`

`#mp_emit_unit p "dir"` writes the build units of a program with a proof of its safety to the
directory `dir`, one file for each part of the program's module and the list `modules.txt` that
names them, which `lake exe mpc --build` reads. The program is one module named `main` that imports
and exports nothing: `ModSrcI.ofProgram` of the closed program of the program's library when
`mp program` made one, and of the program otherwise. The command refuses a program without `p.safe` as
`mp_entry%` does, naming the missing theorem, and a program proved safe only for 32-bit sizes,
because x64 Linux has 64-bit sizes. The front runs with the Core passes that the options
`mp.opt.<pass>` leave on, and a program that `Mod.build`'s front refuses is refused here, writing
nothing.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- `#mp_emit_unit p "dir"` writes the build unit of a program with a proof of its safety, as the
module doc describes. -/
syntax (name := mpEmitUnit) "#mp_emit_unit " ident ppSpace str : command

@[command_elab mpEmitUnit] def elabMpEmitUnit : CommandElab := fun stx => liftTermElabM do
  let id : Ident := ⟨stx[1]⟩
  let out := stx[2].isStrLit?.getD ""
  -- the safety check of `mp_entry%`, and the library of a program that has none yet
  let p ← realizeGlobalConstNoOverloadWithInfo id
  withoutExporting (addLibOf p)
  let _ ← withRef id (mkEntry p p.toString "")
  let env ← getEnv
  let thm := [p ++ `safe, p ++ `safe64, p ++ `safe32].find? env.contains |>.getD (p ++ `safe)
  if thm == p ++ `safe32 then
    throwErrorAt id "refused: `{p}` is proved safe only for 32-bit sizes, as `{thm}`, and \
      x64-linux has 64-bit sizes"
  let desc := ((← findDocString? env p).getD "").splitOn "\n" |>.head!
  let src := if env.contains (p ++ `compLib) then
      mkApp2 (Lean.mkConst ``ModSrcI.ofProgram) (toExpr "main") (mkApp (Lean.mkConst ``LibProgram.closed)
        (mkApp2 (Lean.mkConst ``Compile.Lib.lp) (Lean.mkConst p) (Lean.mkConst (p ++ `compLib))))
    else mkApp2 (Lean.mkConst ``ModSrcI.ofProgram) (toExpr "main") (Lean.mkConst p)
  let ms ← mkListLit (Lean.mkConst ``ModSrcI) [src]
  let o := mkApp (Lean.mkConst ``emitOptions) (mkApp3 (Lean.mkConst ``Opt.Config.mk)
    (toExpr Opt.Config.all.rounds) (toExpr (optOn (← getOptions))) (toExpr ([] : List String)))
  let e := mkAppN (Lean.mkConst ``ModUnit.writeAll)
    #[o, toExpr out, ms, toExpr (p.toString, desc), toExpr [thm.toString]]
  match ← (← evalEmit e : IO _) with
  | .ok n => logInfo m!"wrote {n} build units to {out}; safety: `{thm}`"
  | .error err => throwError "compile refused `{p}`: {err}"

end Millipede.Meta
