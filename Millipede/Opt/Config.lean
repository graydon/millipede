module

public import Millipede.Opt.ShortC
public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# Which Core passes run

`Config` has one switch per pass, all on by default, and the number of rounds for which the list of
passes is repeated, so that a later round folds what an earlier one exposed, such as a constant that
inlining produced. The pass `shortc` shares the switch of `strength`.
`Config.optimize costModel frameModel p` runs the enabled passes that admit `costModel`, each
applied under the resource guard. With every switch off it returns `p` itself, so `Config.none`
gives the unoptimised compiler.

`Config.parse` reads the option string of the drivers, from `MP_OPT` or `mpc --opt`. It is `all`,
`none`, or a comma-separated list of pass names, each optionally prefixed with `-`. Names alone
enable only those passes, and `-name` entries disable those passes and keep the rest on.

## Theorem map

`Config.optimize_sim` says that the optimised program is `Sim` to the source, from
`rounds_sim` of Pass.lean, and `Config.optimize_none` that with every pass off it is the source.
`Config.optimize_pathLe` in Steps.lean bounds its steps.
-/

namespace Millipede.Opt

/-- The switches of the Core passes. This is data, read from the command line. -/
structure Config where
  /-- the number of rounds of the list of passes -/
  rounds : Nat := 2
  /-- the names of the enabled passes -/
  on : List String := []
  /-- the callees that `inline` leaves called: the functions that another module calls and that
  are not declared `inline` -/
  noInline : List String := []
deriving Repr, DecidableEq

/-- The registered passes, in the order they run within a round, where `inline` leaves the
callees `nl` called and every pass leaves the bodies of the callees `imports` as they are. A module
names in `imports` the functions it imports, whose bodies at its call sites must stay those that the
exporting module was compiled from. -/
def registry (nl : List String) (imports : List String := []) : List Pass :=
  match imports with
  | [] => [inlinePass nl, foldPass, dcePass, strengthPass, scPass]
  | imports => [inlinePassO imports nl, foldPassO imports, dcePassO imports, strengthPassO imports,
      scPassO imports]

/-- The names of the switches of the registered passes. -/
def names : List String := ((registry []).map (·.switch)).eraseDups

/-- Every pass on. -/
def Config.all : Config := { on := names }

/-- Every pass off, which gives the unoptimised compiler. -/
def Config.none : Config := { on := [] }

/-- The enabled passes, in registry order. -/
def Config.passes (o : Config) (imports : List String := []) : List Pass :=
  (registry o.noInline imports).filter (o.on.contains ·.switch)

/-- The enabled passes that run under cost model `costModel`. -/
def Config.passesAt (o : Config) (costModel : CostModel) (imports : List String := []) : List Pass :=
  (o.passes imports).filter (·.costOk costModel)

/-- The optimiser, which runs the enabled passes that `costModel` admits `o.rounds` times at cost
model `costModel` and frame model `frameModel`, each under the resource guard and each leaving the
bodies of the callees `imports` as they are. -/
def Config.optimize (o : Config) (costModel : CostModel) (frameModel : FrameModel) (p : Program)
    (imports : List String := []) : Program :=
  if o.passes.isEmpty then p else Opt.rounds costModel frameModel (o.passesAt costModel imports) o.rounds p

/-- The optimised program is an optimisation of the source. -/
theorem Config.optimize_sim (o : Config) (costModel : CostModel) (frameModel : FrameModel) (p : Program)
    (imports : List String := []) : (o.optimize costModel frameModel p imports).Sim costModel frameModel p := by
  unfold Config.optimize; split
  · exact Sim.refl p
  · exact rounds_sim costModel frameModel _ _ p

/-- With every pass off, the optimiser is the identity. -/
theorem Config.optimize_none (costModel : CostModel) (frameModel : FrameModel) (p : Program) :
    Config.none.optimize costModel frameModel p = p := by
  simp [Config.optimize, Config.passes, Config.none]

/-- Reads an option string, which is `all`, `none`, or comma-separated pass names, where `name`
enables only the named passes and `-name` disables one and keeps the rest. An unknown name is
refused. -/
def Config.parse (s : String) : Except String Config :=
  let items := (s.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")
  if items == ["all"] || items.isEmpty then .ok Config.all
  else if items == ["none"] then .ok Config.none
  else
    let bad := items.filter fun i => !names.contains (if i.startsWith "-" then (i.drop 1).toString else i)
    if !bad.isEmpty then
      .error s!"unknown optimisation pass(es) {bad} (known: {", ".intercalate names})"
    else if items.all (·.startsWith "-") then
      .ok { on := names.filter fun n => !items.contains ("-" ++ n) }
    else if items.any (·.startsWith "-") then
      .error "MP_OPT: either names (enable only those) or -names (disable those), not both"
    else .ok { on := names.filter items.contains }

/-- The configurations that enable the proper prefixes of `o`'s passes, longest first, to which
`compileWith` falls back when the pipeline refuses the optimised program. -/
def Config.prefixes (o : Config) : List Config :=
  (List.range o.on.length).reverse.map fun n => { o with on := o.on.take n }

/-- The passes that a configuration enables and its rounds, for the ledger, or `none` when no pass
is enabled. -/
def Config.describe (o : Config) : String :=
  if o.passes.isEmpty then "none"
  else s!"{", ".intercalate (o.passes.map (·.name))} ({o.rounds} rounds)"

/-- The configuration with pass `n` switched off. -/
def Config.off (o : Config) (n : String) : Config := { o with on := o.on.filter (· ≠ n) }

/-! ## The callees left called across modules -/

/-- The named functions that program `p` reaches, each once: the callees of `init` and `step` and,
in turn, the callees of their bodies. -/
def reachedFns (p : Program) : List FnDef :=
  go 100000 (p.init.calls ++ p.step.calls) []
where
  go : Nat → List FnDef → List FnDef → List FnDef
    | 0, _, acc => acc.reverse
    | _ + 1, [], acc => acc.reverse
    | fuel + 1, f :: todo, acc =>
      if acc.any (·.name == f.name) then go fuel todo acc
      else go fuel (f.body.calls ++ todo) (f :: acc)

/-- The names of the functions that program `p` reaches. -/
def reachedNames (p : Program) : List String := (reachedFns p).map (·.name)

/-- The callees that `inline` leaves called in program `p`, whose functions sit in modules: each
function that a function of another module calls, or that `init` or `step` calls from the
program's module `top`, and that is not declared `inline`. `modOf n` is the module of the
function named `n` and `inl n` says whether it is declared `inline`. -/
def noInlineOf (p : Program) (modOf : String → String) (top : String) (inl : String → Bool) :
    List String :=
  let cross := fun (m : String) (cs : List FnDef) =>
    cs.filterMap fun c => if modOf c.name != m && !inl c.name then some c.name else none
  (cross top (p.init.calls ++ p.step.calls) ++
    (reachedFns p).flatMap fun f => cross (modOf f.name) f.body.calls).eraseDups

end Millipede.Opt

/-- The function a table returns for a name has that name. -/
theorem Millipede.FnTable.get?_name {T : FnTable} {n : String} {f : FnDef} (h : T.get? n = some f) :
    f.name = n := by
  simpa using List.find?_some h
