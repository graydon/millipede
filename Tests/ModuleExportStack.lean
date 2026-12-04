module

public import Tests.Sep.Modular
meta import Tests.Sep.Modular

@[expose] public section

/-!
# Tests for the refusal of an export that does not fit its source's stack

A module that imports a function assumes the function's source definition, so the module compile
refuses an export whose optimised definition has a larger Core stack charge than its source or keeps
in words a parameter or result that the source does not, and an export whose recorded stack does
not hold its source's block. The suite gives the first check a source function that returns a
constant and an optimised function of the same name that first binds a pair of words, which
enlarges its stack charge. The check refuses the larger function as the optimised one, passes the
smaller one and a function compared with itself, and refuses a function that either table does not
define. The modules of Tests/Sep/C.lean pass both checks, and `Tests.splitCompile` compiles them. The
seeded bugs give the export `sum2` the body of the larger `big`: as its optimised definition, as an
inliner that raised its stack would, the first check refuses it, and as its source definition,
whose block the recorded stack of `sum2` does not hold, the second check refuses it.
-/

namespace Millipede.Tests.ModuleExportStack

open Millipede Millipede.Tests.Sep.Modular

/-- The name of an export of module A of Tests/Sep/C.lean. -/
def fname : String := "Millipede.Tests.Sep.A.sum2"

/-- A function that returns 0. -/
def small : FnDef := ⟨fname, [], .u64, .atom (.lit 0)⟩

/-- The function `small` with a pair of words bound first, which its block holds. -/
def large : FnDef := ⟨fname, [], .u64, .let_ (s := .pair .u64 .u64) (.atom (.lit (0, 0))) (.atom (.lit 0))⟩

/-- The message of the check of `names` with source table `src` and optimised table `opt`, and
`ok` when it passes. -/
def outcome (src opt : FnTable) (names : List String := [fname]) : String :=
  match Mod.checkExportStack x64Linux.frameModel src opt names with
  | .ok _ => "ok"
  | .error e => e

/-- The refusal that names the functions `names`. -/
def refusalOf (names : List String) : String :=
  s!"modules: the optimised functions {names} need more stack or more words than their source functions, which the modules that import them assume"

/-- The refusal that names the function `fname`. -/
def refusal : String := refusalOf [fname]

#guard small.coreStack x64Linux.frameModel < large.coreStack x64Linux.frameModel
#guard outcome [small] [large] = refusal
#guard outcome [large] [small] = "ok"
#guard outcome [large] [large] = "ok"
#guard outcome [] [small] = refusal
#guard outcome [small] [] = refusal

/-- The names of the functions of the modules of Tests/Sep/C.lean at the default options, which
they export. -/
def exports : List String :=
  match Mod.driverSplit {} modOfName "top" [] Sep.C.prog x64Linux with
  | .ok srcs => srcs.flatMap fun s => s.fns.map (·.name)
  | .error _ => []

/-- The source table of Tests/Sep/C.lean. -/
def srcTable : FnTable := Mod.coreDefs Sep.C.prog

/-- The optimised table of Tests/Sep/C.lean at the default options. -/
def optTable : FnTable := Mod.coreDefs (Mod.optimized {} x64Linux Sep.C.prog)

#guard exports.contains fname
#guard outcome srcTable optTable exports = "ok"
#guard (Tests.splitCompile {} modOfName "top" [] Sep.C.prog x64Linux).toBool

/-- The function `sum2` with the body of `big`, which needs more stack. -/
def raised : Option FnDef :=
  (Mod.resultDef optTable "Millipede.Tests.Sep.A.big").map fun f => { f with name := fname }

-- The seeded bug: the optimised table with `sum2` replaced by `raised` is refused.
#guard ((raised.map (·.coreStack x64Linux.frameModel)).getD 0) >
  ((Mod.resultDef srcTable fname).map (·.coreStack x64Linux.frameModel)).getD 0
-- Module top's private copy `sum2%top` is compared as `sum2`, so it is refused too.
#guard outcome srcTable (raised.toList ++ optTable) exports = refusalOf [fname, fname ++ "%top"]

/-- The compiled modules of Tests/Sep/C.lean at the default options. -/
def outs : List Mod.Out :=
  match (Mod.driverSplit {} modOfName "top" [] Sep.C.prog x64Linux).bind fun srcs =>
      (Mod.Tgt.of? x64Linux {}).elim (.error "") fun T => Mod.compileAll T {} srcs with
  | .ok outs => outs
  | .error _ => []

#guard !outs.isEmpty
#guard Mod.frameExceeds srcTable outs = []

-- The seeded bug: the source table with `sum2` given the body of `big`, whose block the recorded
-- stack of `sum2` does not hold, is refused for `sum2` and its private copy.
#guard Mod.frameExceeds (raised.toList ++ srcTable) outs = [fname, fname ++ "%top"]
#guard Mod.frameExceeds [] outs = exports

end Millipede.Tests.ModuleExportStack
