module

public import Millipede.Meta.EmitUnit
public import Millipede.Meta.EmitMod
public import Examples.Top.Examples
public import Millipede.Top.BuildOne
public import Tests.EmitModSep
meta import Millipede.Meta.EmitUnit
meta import Millipede.Meta.EmitMod
meta import Examples.Top.Examples
meta import Millipede.Top.BuildOne
meta import Tests.EmitModSep

@[expose] public section

/-!
# Build units

`ModUnit.writeAll` writes one build unit per module of a program, and `mpc --build` compiles the
units in order and links them. The program `mbProg` here calls `blend` of the Lean module
`Tests.Sep.B`, which calls `mix`, `twist` and `addN` of `Tests.Sep.A`, so it has three modules,
whose sources `#mp_emit_mod` declares, those of `Tests.Sep.A` and `Tests.Sep.B` in Tests/EmitModSep.lean. The suite writes their units to `.lake/test-modbuild`,
builds them from the files in process and requires the bytes of `Mod.buildAll` on the module
sources, linked, and writes those bytes to `.lake/test-modbuild.ref`.
`scripts/check/build-check.sh` requires `mpc --build` to write the same bytes and runs them. The
one-module unit of `pooltally` that `#mp_emit_unit` writes gives the bytes of `Mod.buildSrc` of the library's source, and
building the units in the wrong order is refused because an import has no signature yet.
-/

namespace Millipede.Tests.ModBuild

open Millipede Millipede.Tests.Sep

mp extern noreturn "exit" mbExit (code : UInt64) : UInt64

/-- The root starts at 0. -/
mp def mbInit : UInt64 := 0

/-- Counts the steps, and at the third exits with the status `blend 3 + mix 1`. -/
mp def mbStep (r : &mut UInt64) : Unit := do
  r := r +% 1
  if r == 3 then
    let _x := mbExit (B.blend r +% A.mix 1)
    ()
  else ()

mp program mbProg (root : UInt64) init mbInit step mbStep

/-! ## Units of three modules -/

#guard_msgs (drop info) in
#mp_emit_mod ".lake/test-modbuild-ifaces"

/-- The sources of the program's three modules, in the order of their imports. -/
def srcs : List ModSrcI := [Tests.Sep.A.modSrcI, Tests.Sep.B.modSrcI, Tests.ModBuild.modSrcI]

/-- info: Except.ok 11 -/
#guard_msgs in
#eval ModUnit.writeAll {} ".lake/test-modbuild" srcs
  ("Millipede.Tests.ModBuild.mbProg", "") ["Millipede.Tests.ModBuild.mbProg.safe"]

/-- The exit status of the program, computed in Lean: `blend 3 + mix 1`, where `addN (n := 3) 0`
is 3. -/
def expected : UInt64 :=
  let mix := fun (x : UInt64) => x * 3 + 7
  let twist := fun (x y : UInt64) => mix x + mix y * 5
  (twist 3 4 + mix 3 + 3 + mix 1) % 256

/-- The units listed in the file `modules.txt` of directory `dir`, read from their files. -/
def readUnits (dir : String) : IO (Except String (List ModUnit)) := do
  let names := ((← IO.FS.readFile (dir ++ "/modules.txt")).splitOn "\n").filter (· ≠ "")
  let mut us : Array ModUnit := #[]
  for n in names do
    match ModUnitFile.read (← IO.FS.readBinFile (dir ++ "/" ++ n)).data.toList with
    | .ok u => us := us.push u
    | .error e => return .error e
  return .ok us.toList

/-- The image of the program's module sources compiled by `Mod.buildAll` and linked, in process. -/
def refImage : Except String (List UInt8) := do
  Mod.link (Mod.x64Tgt {}) (← Mod.buildAll {} srcs)

/-- The image that the units read from `dir` build and link to, as `mpc --build` builds them. -/
def unitImage (dir : String) : IO (Except String (List UInt8)) := do
  match ← readUnits dir with
  | .error e => return .error e
  | .ok us => return do
    let outs ← ModUnit.buildAll {} us
    ModUnit.link {} us outs

-- The units are the parts of the three modules in the order of compilation, each with its imports,
-- and the root's part comes last.
/-- info: Except.ok [("Millipede.Tests.Sep.A.big", 0),
 ("Millipede.Tests.Sep.A.extra", 0),
 ("Millipede.Tests.Sep.A.keep", 0),
 ("Millipede.Tests.Sep.A.mix", 0),
 ("Millipede.Tests.Sep.A.sum2", 0),
 ("Millipede.Tests.Sep.A.twist", 1),
 ("Tests.Sep.B.Millipede.Tests.Sep.A.addN$3", 0),
 ("Millipede.Tests.Sep.B.blend", 3),
 ("Tests.ModBuild.Millipede.Tests.ModBuild.mbInit", 0),
 ("Tests.ModBuild.Millipede.Tests.ModBuild.mbStep", 2),
 ("Tests.ModBuild", 4)] -/
#guard_msgs in
#eval show IO _ from do
  return (← readUnits ".lake/test-modbuild").map (·.map fun u => (u.name, u.imports.length))

-- The units read from the files build the bytes of `Mod.buildAll` on the sources, which are
-- written, with the exit status, for scripts/check/build-check.sh.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok bs ← unitImage ".lake/test-modbuild" | return false
  let .ok ref := refImage | return false
  IO.FS.writeBinFile ".lake/test-modbuild.ref" ⟨ref.toArray⟩
  IO.FS.writeFile ".lake/test-modbuild.expect" s!"{expected}\n"
  return bs == ref

-- Each unit compiles against its own interfaces, so the units built in the reverse order give the
-- same outputs.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok us ← readUnits ".lake/test-modbuild" | return false
  let .ok rev := ModUnit.buildAll {} us.reverse | return false
  let .ok fwd := ModUnit.buildAll {} us | return false
  let key := fun (o : Mod.Out) => (o.exports, o.imports, o.calls, o.frames, o.datas)
  return rev.reverse.map key == fwd.map key

/-! ## One module -/

/-- info: wrote 8 build units to .lake/test-modbuild-pool; safety: `Millipede.Examples.PoolTally.prog.safe` -/
#guard_msgs in
#mp_emit_unit Examples.PoolTally.prog ".lake/test-modbuild-pool"

-- One module that holds every function of the program's library builds the bytes of `Mod.buildSrc` of its source.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok bs ← unitImage ".lake/test-modbuild-pool" | return false
  let some src := Examples.librarySrcs.lookup "pooltally" | return false
  return match Mod.buildSrc {} src with
    | .ok ref => bs == ref.data.toList
    | .error _ => false

/-- Reading a build unit file gives back the unit written. -/
example (u : ModUnit) : ModUnitFile.read (ModUnitFile.write u) = .ok u := ModUnitFile.read_write u

end Millipede.Tests.ModBuild
