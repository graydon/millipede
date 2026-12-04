module

public import Lean
public import Millipede.Meta.EntryCheck
public import Millipede.Top.ModPlan
public import Millipede.Top.ModUnit
public meta import Millipede.Meta.EntryCheck
public meta import Millipede.Top.ModPlan
public meta import Millipede.Top.ModUnit

@[expose] public meta section

/-!
# `#mp_emit_mods` and `#mp_mod_srcs`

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
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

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
    addDef nm (Lean.mkConst ``ModSrc) (mkApp3 (Lean.mkConst ``Mod.Plan.src) P lib (← planExpr pl))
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
    -- the library's closed program, which is `p` with each callee's body shared among its call
    -- sites, so that reading its C functions does not walk a copy of a body per call path
    let root := if hasLib then
        mkApp (Lean.mkConst ``LibProgram.closed)
          (mkApp2 (Lean.mkConst ``Compile.Lib.lp) P (Lean.mkConst (p ++ `compLib)))
      else P
    let e := mkAppN (Lean.mkConst ``ModUnit.writeAll)
      #[o, toExpr out, root, ms, toExpr (p.toString, desc), toExpr thms]
    match ← (← evalEmit e : IO _) with
    | .ok n => logInfo m!"wrote {n} build units to {out}; safety: `{thm}`"
    | .error err => throwError "compile refused `{p}`: {err}"

end Millipede.Meta
