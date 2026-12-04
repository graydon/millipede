module

public import Millipede.Meta.MpDef
public import Millipede.Top.ModFront
public import Millipede.Top.ModPlan
public import Millipede.Object.ModuleC
meta import Millipede.Meta.MpDef
meta import Millipede.Top.ModFront
meta import Millipede.Top.ModPlan
meta import Millipede.Object.ModuleC

@[expose] public section

/-!
# Exports with reference parameters

The front compiles a library module's export that has a reference view in place, so its code takes
the address of each referent, writes its `&mut` referents and returns only its declared result, as
its signature records. Here the module `lib` exports `bump`, which adds 5 to the word its `&mut`
parameter refers to, `peek`, which reads a struct through a shared reference, `sum2`, which reads
two cells of a slice, and the word function `viaRefs`, which calls all three inside `lib`. A slice
parameter lends the whole of its type's bytes and is followed by its length as a word. The root
module, compiled alone against `lib`'s signatures, calls `viaRefs`, its own `triple`, the
reference exports `bump`, `peek` and `sum2` directly with its own locals, and the C function
`c_refs` of Tests/cext/refexport.c, which calls `bump`, `peek` and `sum2` by their C names with the
addresses of its own locals. The linked program exits with
`viaRefs 10 + c_refs 10 + 1 + 9 + 6`, which is `29 + 42 + 1 + 9 + 6 = 87` when the exports update
and read their caller's memory.
scripts/check/refexport-check.sh links the object with the C file by the system linker and runs it.

`Mod.build` refuses an export with a reference view whose `&mut` referent has padding, here `setZ`,
because Core does not fix the padding bytes the export leaves in its caller's memory. An export
without a reference view is compiled as a callee by value, so `Mod.build` refuses one that returns
its result through memory, here `triple`. The front refuses a module that passes a slice parameter
of an import a view of fewer cells than its type has, here `pShort`'s call of `sum2`, because the
export may read all of them.

Without its reference views the front refuses `lib`, because the export by value and the callee
of `viaRefs`'s reference call are two functions of one name. The seeded bug of the script's
`--selftest` is `objByValue`, `lib` with `bump`, `peek` and `sum2` replaced by those callees by value, which
read the address their caller passes as the value itself, so the program does not exit with 87.
-/

namespace Millipede.Tests.RefExport

open Millipede

set_option mp.autoSafe false

/-- Two words, which `peek` reads through a shared reference. -/
structure Pair where
  a : UInt64
  b : UInt64
deriving Data

/-- Adds 5 to the word that `x` refers to. -/
mp def bump (x : &mut UInt64) : Unit := do
  x := x +% 5

/-- The sum of the two words of the pair that `p` refers to, plus 1. -/
mp def peek (p : &Pair) : UInt64 := p.a +% p.b +% 1

/-- The first cell of a slice plus twice the second, an export with a slice parameter, which lends
the whole of its type's 32 bytes. -/
mp def sum2 (s : &[UInt64; 4]) requires 2 ≤ s.len.toNat : UInt64 :=
  s[0] +% s[1] *% 2

/-- A word and a byte, followed by seven bytes of padding. -/
structure Padded where
  x : UInt64
  z : UInt8
deriving Data

/-- Sets the byte of the struct that `p` refers to, which leaves its padding as it was. -/
mp def setZ (p : &mut Padded) : Unit := do
  p.z := 1

/-- Three copies of a word, a result too large for the returned words. -/
mp def triple (x : UInt64) : UInt64 × UInt64 × UInt64 := ⟨x, ⟨x, x⟩⟩

/-- Bumps a copy of `x`, peeks at the pair of the bumped copy and `x`, and adds `sum2` of a slice
of ones: `x + 5 + x + 1 + 3`. -/
mp def viaRefs (x : UInt64) : UInt64 := do
  let mut v := x
  bump (&mut v)
  let p : Pair := { a := v, b := x }
  let ones : Arr UInt64 4 := Vector.replicate 4 1
  peek (&p) +% sum2 (&ones[0...<2])

/-- The C function of Tests/cext/refexport.c, which calls `bump` and `peek`. -/
mp extern c "c_refs" cRefs (x : UInt64) : UInt64
  cost 200
  stack 256

mp extern noreturn "exit" cxExit (code : UInt64) : UInt64

/-- The root starts at 0. -/
mp def rInit : UInt64 := 0

/-- Exits with `viaRefs 10 + c_refs 10 + 1 + 9 + 6`: the 1 from `triple`, the 9 from `peek` of the
pair of 1 bumped by `bump` and 2, and the 6 from `sum2` of a whole array of twos. -/
mp def rStep (r : &mut UInt64) : Unit := do
  let a := viaRefs 10
  let c := cRefs 10
  let t := triple 1
  let mut q : Padded := { x := 0, z := 0 }
  setZ (&mut q)
  let mut u : UInt64 := 1
  bump (&mut u)
  let pr : Pair := { a := u, b := 2 }
  let pk := peek (&pr)
  let twos : Arr UInt64 4 := Vector.replicate 4 2
  let s2 := sum2 (&twos[0...<4])
  let _x := cxExit (a +% c +% t.fst +% pk +% s2)
  ()

mp program pRef (root : UInt64) init rInit step rStep

/-- Exits with `sum2` of the first two cells of an array of twos, a call that lends `sum2` fewer
bytes than its parameter's type. -/
mp def shortStep (r : &mut UInt64) : Unit := do
  let twos : Arr UInt64 4 := Vector.replicate 4 2
  let s2 := sum2 (&twos[0...<2])
  let _x := cxExit s2
  ()

mp program pShort (root : UInt64) init rInit step shortStep

/-- A Core function of `pRef` by name. -/
def defOf (n : String) : FnDef :=
  ((Mod.coreDefs pRef).get? ("Millipede.Tests.RefExport." ++ n)).getD ⟨"", [], .unit, .atom (.lit ())⟩

/-- The library module `lib` exporting the functions `names` of `pRef`, with the reference views
of `bump` and `peek`. -/
def modLib (names : List String) : ModSrc :=
  let fns := names.map defOf
  { name := "lib", own := fns, exports := fns.map (·.name), imports := [], cImports := [], root := none,
    refs := Mod.refDefsOf pRef (Mod.coreDefs pRef) }

/-- The root module of `pRef`, which imports `viaRefs` and the reference exports `bump`, `peek` and
`sum2`, and declares `c_refs`. -/
def modRoot : ModSrc :=
  let lib := ["bump", "peek", "sum2", "viaRefs"].map defOf
  { name := "root", own := (Mod.coreDefs pRef).filter (fun f => !lib.any (·.name == f.name)),
    exports := [], imports := lib, cImports := pRef.cExts, root := some pRef,
    refs := Mod.refDefsOf pRef (Mod.coreDefs pRef) }

/-- The module `lib` exporting `names`, compiled alone, or the refusal. -/
def built (names : List String) : Except String Unit :=
  (Mod.build {} (modLib names) fun _ => none).map fun _ => ()

-- Reference exports compile, and their signatures record a writable and a read-only reference.
#guard (built ["bump"]).toBool
#guard ((do
    let out ← Mod.build {} (modLib ["bump", "peek"]) fun _ => none
    pure (out.exports.map fun (sg : Mod.Sig) => sg.conv.kinds)) |>.toOption) ==
      some ([[.ref true], [.ref false]] : List (List ParamKind))
-- A slice parameter is recorded as a reference that lends the whole type, 4 cells of 8 bytes, and
-- its hidden length as a word.
#guard ((do
    let out ← Mod.build {} (modLib ["sum2"]) fun _ => none
    pure (out.exports.map fun (sg : Mod.Sig) => (sg.conv.kinds, sg.conv.sizes))) |>.toOption) ==
      some [([.word, .ref false], [0, 32])]

/-- info: Except.error "module lib: export Millipede.Tests.RefExport.setZ writes a referent or returns a result with padding, which separately compiled modules do not support yet" -/
#guard_msgs in
#eval built ["setZ"]

/-- info: Except.error "module lib: export Millipede.Tests.RefExport.triple returns its result through memory, which separately compiled modules do not support yet" -/
#guard_msgs in
#eval built ["triple"]

/-- The two modules compiled in order, the root against `lib`'s signatures, with `lib` compiled
from `m`. -/
def outsWith (m : ModSrc) : Except String (List Mod.Out) := do
  let a ← Mod.build {} m fun _ => none
  let r ← Mod.build {} modRoot fun n => a.exports.find? (·.name == n)
  pure [a, r]

/-- The object of the two modules for the system linker. -/
def objRef : Except String Compile.SysObject := do
  Mod.objectC (Mod.x64TgtC {}) (← outsWith (modLib ["bump", "peek", "sum2", "viaRefs"]))

/-- The seeded bug: `lib` with `bump` and `peek` replaced by the callees by value that the front
makes of them without their reference views, so each reads the address its caller passes as the
value itself. -/
def objByValue : Except String Compile.SysObject := do
  let byValue ← Mod.front {} { modLib ["bump", "peek", "sum2"] with refs := [] }
  let s ← Mod.front {} (modLib ["bump", "peek", "sum2", "viaRefs"])
  let fns := s.fns.map fun f => (byValue.fns.find? (·.name == f.name)).getD f
  let a ← Mod.compile (Mod.x64Tgt {}) {} { s with fns } fun _ => none
  let r ← Mod.build {} modRoot fun n => a.exports.find? (·.name == n)
  Mod.objectC (Mod.x64TgtC {}) [a, r]

-- Without its reference views the front makes two functions of each of the names `bump` and
-- `peek`, the export by value and the callee of `viaRefs`'s reference call, and refuses `lib`.
/-- info: Except.error "module lib: export Millipede.Tests.RefExport.bump is not a function of the module's unit" -/
#guard_msgs in
#eval (Mod.front {} { modLib ["bump", "peek", "viaRefs"] with refs := [] }).map fun _ => ()

#guard objRef.toBool

-- A root module that passes an import's slice parameter a view of two of its four cells is refused,
-- because the export may read all four.
/-- info: Except.error "module root: a call of import Millipede.Tests.RefExport.sum2 passes a view of part of a referent" -/
#guard_msgs in
#eval (Mod.front {} { modRoot with
    own := (Mod.coreDefs pShort).filter (·.name != (defOf "sum2").name), imports := [defOf "sum2"],
    root := some pShort, refs := Mod.refDefsOf pShort (Mod.coreDefs pShort) }).map fun _ => ()
#guard objByValue.toBool

end Millipede.Tests.RefExport
