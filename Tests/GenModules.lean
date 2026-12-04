module

public import Millipede.Meta.Emit
public import Millipede.Link.Headline
public import Millipede.Object.ModuleC
public import Tests.Gen.Main
meta import Millipede.Meta.Emit
meta import Millipede.Link.Headline
meta import Millipede.Object.ModuleC
meta import Tests.Gen.Main

@[expose] public section

/-!
# Instances of generic functions in separately compiled modules

The program of `Tests/Gen/Main.lean` calls instances of the generic functions `addN` and `twiceN`
of `Tests/Gen/Lib.lean`, directly and through `Tests/Gen/Mid.lean`. `#mp_mod_srcs` scans the
program's table, in which each instance appears once, and places every instance among the own
functions of the module that defines its generic function, which exports the instances that other
modules call. An importer imports an instance by its name, as any other function, and records the
declaration of the generic function for it. Each module then compiles alone against the signatures
of the modules before it.

scripts/check/genmod-check.sh links the object of the three modules with Tests/cext/gen.c, whose
`c_gen` calls two instances by their C names, and runs it: the program exits with 46. Its seeded
bug is `objSwapped`, in which the defining module compiles the bodies of the instances `addN` at 3
and at 7 under each other's names, so the program does not exit with 46.
-/

namespace Millipede.Tests.GenModules

open Millipede

/-- info: declared the sources of 3 modules of `Millipede.Tests.Gen.Main.prog` and `Millipede.Tests.Gen.Main.prog.modSrcs_resolved` and `Millipede.Tests.Gen.Main.prog.modSrcs_built` -/
#guard_msgs in
#mp_mod_srcs Millipede.Tests.Gen.Main.prog

/-- The three modules of the program fit together, instances included. -/
theorem gen_linkSrc : LinkSrc Gen.Main.prog.modSrcs := LinkSrc.of_resolved Gen.Main.prog.modSrcs_resolved

/-- The table name of the instance of `Tests.Gen.Lib`'s generic function `g` at the size `k`. -/
def inst (g : String) (k : Nat) : String := s!"Millipede.Tests.Gen.Lib.{g}${k}"

-- The defining module owns the four instances that the program reaches, `addN` at 3 once although
-- two modules call it, and exports the three that other modules call. Its own `twiceN` at 2 calls
-- `addN` at 2, which no other module calls.
#guard Gen.Main.prog.modSrcs.map (fun m => (m.name, m.own.map (·.name), m.exports)) ==
  [("Tests.Gen.Lib", [inst "twiceN" 2, inst "addN" 2, inst "addN" 7, inst "addN" 3],
      [inst "twiceN" 2, inst "addN" 7, inst "addN" 3]),
   ("Tests.Gen.Mid", ["Millipede.Tests.Gen.Mid.mid"], ["Millipede.Tests.Gen.Mid.mid"]),
   ("Tests.Gen.Main", ["Millipede.Tests.Gen.Main.gStep"], [])]
-- The client modules import the instances by name and record for each the declaration of its
-- generic function, so the declaration the link compares names the generic function.
#guard Gen.Main.prog.modSrcs.map (·.imports.map (·.name)) ==
  [[], [inst "twiceN" 2, inst "addN" 3], ["Millipede.Tests.Gen.Mid.mid", inst "addN" 7, inst "addN" 3]]
#guard Gen.Main.prog.modSrcs.all fun m => m.decls.all fun (n, d) =>
  d.name == ((n.splitOn "$").headD n)

/-- The modules compiled in order, each against the signatures of the modules before it. -/
def outs : Except String (List Mod.Out) := Mod.buildAll {} Gen.Main.prog.modSrcs

-- Every module compiles, and the defining module's object exports every instance it owns.
#guard (outs.map fun os => os.map (·.exports.map (·.name))).toOption ==
  some [[inst "addN" 2, inst "addN" 3, inst "addN" 7, inst "twiceN" 2],
        ["Millipede.Tests.Gen.Mid.mid"], ["mp_main"]]

/-- The object of the three modules for the system linker. -/
def objGen : Except String Compile.SysObject := do Mod.objectC (Mod.x64TgtC {}) (← outs)

/-- Module source `m` with the bodies of its own functions named `a` and `b` swapped, names kept. -/
def swap (a b : String) (m : ModSrc) : ModSrc :=
  let byName := fun n f => ((m.own.get? n).map fun (g : FnDef) => { g with name := f.name }).getD f
  { m with own := m.own.map (fun f => if f.name == a then byName b f else if f.name == b then byName a f else f),
           tab := none }

/-- The seeded bug: the defining module compiled with the bodies of `addN` at 3 and at 7 under each
other's names. -/
def objSwapped : Except String Compile.SysObject := do
  let ms := Gen.Main.prog.modSrcs.map fun m =>
    if m.name == "Tests.Gen.Lib" then swap (inst "addN" 3) (inst "addN" 7) m else m
  Mod.objectC (Mod.x64TgtC {}) (← Mod.buildAll {} ms)

#guard objGen.toBool && objSwapped.toBool

end Millipede.Tests.GenModules
