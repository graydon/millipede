module

public import Millipede.Meta.EmitMod
public import Millipede.Top.ModFrontL
public import Tests.Sep.C
public import Tests.Sep.Cross
meta import Millipede.Meta.EmitMod
meta import Millipede.Top.ModFrontL
meta import Tests.Sep.C
meta import Tests.Sep.Cross

@[expose] public section

/-!
# The modules of `Tests.Sep`, each compiled from the source that `#mp_emit_mod` declares

`#mp_emit_mod` declares the source `M.modSrcI` of each Lean module of the program `Sep.C.prog`,
which are `Tests.Sep.A`, `Tests.Sep.B` and `Tests.Sep.C`, and of `Tests.Sep.Cross`, whose one Lean
module holds both its library and its program. Each source holds the module's own functions and
the interfaces of its imports. `Mod.buildAll` compiles A, B and C in order, and `Mod.link` links
them. The image of `Sep.C.prog` goes to `.lake/test-emitmod/sep`, where
scripts/check/modsrci-check.sh runs it and checks its exit status against the one Lean computes.
-/

#mp_emit_mod ".lake/test-emitmod/units" for Tests.Sep.A
#mp_emit_mod ".lake/test-emitmod/units" for Tests.Sep.B
#mp_emit_mod ".lake/test-emitmod/units" for Tests.Sep.C
#mp_emit_mod ".lake/test-emitmod/units" for Tests.Sep.Cross

namespace Millipede.Tests.EmitModSep

open Millipede

/-- The outputs of modules A and B of `Sep.C.prog`, each compiled by `Mod.build` from its emitted
source. -/
def outsAB : Except String (List Mod.Out) :=
  Mod.buildAll {} [Tests.Sep.A.modSrcI, Tests.Sep.B.modSrcI]

/-- The outputs of A, B and C, each compiled by `Mod.build` against the signatures of the modules
before it. C's step passes a view of part of an array to `A.sum2` by its signature. -/
def outsSep : Except String (List Mod.Out) :=
  Mod.buildAll {} [Tests.Sep.A.modSrcI, Tests.Sep.B.modSrcI, Tests.Sep.C.modSrcI]

/-- The image of `Sep.C.prog` from the emitted sources. -/
def imageSep : Except String (List UInt8) := do Mod.link (Mod.x64Tgt {}) (← outsSep)

/-- The image of `Cross.prog` from its emitted source, compiled by `Mod.build`. -/
def imageCross : Except String (List UInt8) := do
  Mod.link (Mod.x64Tgt {}) (← Mod.buildAll {} [Tests.Sep.Cross.modSrcI])

-- A compiles alone and B against A's signatures. B compiles its own copy of the instance
-- `A.addN$3`, because a module that calls an instance of a generic function compiles it.
/-- info: Except.ok [("Millipede.Tests.Sep.A.big", ["Millipede.Tests.Sep.A.big"], []),
 ("Millipede.Tests.Sep.A.extra", ["Millipede.Tests.Sep.A.extra"], []),
 ("Millipede.Tests.Sep.A.keep", ["Millipede.Tests.Sep.A.keep"], []),
 ("Millipede.Tests.Sep.A.mix", ["Millipede.Tests.Sep.A.mix"], []),
 ("Millipede.Tests.Sep.A.sum2", ["Millipede.Tests.Sep.A.sum2"], []),
 ("Millipede.Tests.Sep.A.twist", ["Millipede.Tests.Sep.A.twist"], ["Millipede.Tests.Sep.A.mix"]),
 ("Tests.Sep.B.Millipede.Tests.Sep.A.addN$3", ["Tests.Sep.B.Millipede.Tests.Sep.A.addN$3"], []),
 ("Millipede.Tests.Sep.B.blend",
  ["Millipede.Tests.Sep.B.blend"],
  ["Tests.Sep.B.Millipede.Tests.Sep.A.addN$3", "Millipede.Tests.Sep.A.mix", "Millipede.Tests.Sep.A.twist"])] -/
#guard_msgs (whitespace := lax) in
#eval outsAB.map (·.map fun o => (o.name, o.exports.map (·.name), o.imports.map (·.name)))

-- The root module exports nothing of its own.
#guard Tests.Sep.C.modSrcI.exports.isEmpty && Tests.Sep.C.modSrcI.root.isSome

-- `Cross` builds from its one source and links. Its program never exits, so it is not run.
/-- info: Except.ok false -/
#guard_msgs (whitespace := lax) in
#eval imageCross.map (·.isEmpty)

-- The image of `Sep.C.prog` is written for scripts/check/modsrci-check.sh, which runs it.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok bs := imageSep | return false
  IO.FS.createDirAll ".lake/test-emitmod"
  IO.FS.writeBinFile ".lake/test-emitmod/sep" ⟨bs.toArray⟩
  return true

end Millipede.Tests.EmitModSep
