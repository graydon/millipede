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
parameter is followed by its length as a word and lends the cells its length counts. `lib` also
exports two functions by value: `triple`, whose result comes back through a result pointer, and
`second`, whose struct parameter arrives as the address of a copy that its caller makes. The root
module, compiled alone against `lib`'s signatures, calls `viaRefs`, `triple`, `second`, the
reference exports `bump`, `peek` and `sum2` directly with its own locals, `sum2` also with a view
of two cells from the middle of an array, and the C function `c_refs` of Tests/cext/refexport.c,
which calls `bump`, `peek`, `sum2`, `triple` and `second` by their C names with the addresses of
its own locals. The linked program exits with
`viaRefs 10 + c_refs 10 + 1 + 9 + 6 + 5 + 2`, which is `29 + 52 + 1 + 9 + 6 + 5 + 2 = 104` when
the exports update and read their caller's memory.
scripts/check/refexport-check.sh links the object with the C file by the system linker and runs it.

An export whose `&mut` referent has padding at fixed offsets, here `setZ`, ends with stores that
zero that padding, so it leaves the referent's encoding in its caller's memory. `Mod.build` refuses
an export that would have to zero the padding of every cell of a slice, here `setFirst`, whose
stores would grow with the slice.

Without its reference views the front refuses `lib`, because the export by value and the callee
of `viaRefs`'s reference call are two functions of one name. The seeded bug of the script's
`--selftest` is `objByValue`, `lib` with `bump`, `peek` and `sum2` replaced by those callees by value, which
read the address their caller passes as the value itself, so the program does not exit with 104.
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
the 8 bytes of each cell its length counts. -/
mp def sum2 (s : &[UInt64; 4]) requires 2 ≤ s.len.toNat : UInt64 :=
  s[0] +% s[1] *% 2

/-- A word and a byte, followed by seven bytes of padding. -/
structure Padded where
  x : UInt64
  z : UInt8
deriving Data, Inhabited

/-- Sets the byte of the struct that `p` refers to, which leaves its padding as it was. -/
mp def setZ (p : &mut Padded) : Unit := do
  p.z := 1

/-- Sets the first of a slice of padded structs. -/
mp def setFirst (s : &mut [Padded; 2]) requires 1 ≤ s.len : Unit := do
  s[0] := { x := 1, z := 1 }

/-- Three copies of a word, a result too large for the returned words. -/
mp def triple (x : UInt64) : UInt64 × UInt64 × UInt64 := ⟨x, ⟨x, x⟩⟩

/-- The second word of a pair, which arrives as the address of a copy because it takes two words. -/
mp def second (p : Pair) : UInt64 := p.b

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

/-- Exits with `viaRefs 10 + c_refs 10 + 1 + 9 + 6 + 5 + 2`: the 1 from `triple`, the 9 from `peek`
of the pair of 1 bumped by `bump` and 2, the 6 from `sum2` of a whole array of twos, the 5 from
`sum2` of cells 1 and 2 of the array 1, 1, 2, 9, and the 2 from `second`. -/
mp def rStep (r : &mut UInt64) : Unit := do
  let a := viaRefs 10
  let c := cRefs 10
  let t := triple 1
  let mut q : Padded := { x := 0, z := 0 }
  setZ (&mut q)
  let mut ps : Arr Padded 2 := Vector.replicate 2 { x := 0, z := 0 }
  setFirst (&mut ps[0...<2])
  let mut u : UInt64 := 1
  bump (&mut u)
  let pr : Pair := { a := u, b := 2 }
  let pk := peek (&pr)
  let twos : Arr UInt64 4 := Vector.replicate 4 2
  let s2 := sum2 (&twos[0...<4])
  let mixed : Arr UInt64 4 := #v[1, 1, 2, 9]
  let s3 := sum2 (&mixed[1...<3])
  let sc := second pr
  let _x := cxExit (a +% c +% t.fst +% pk +% s2 +% s3 +% sc)
  ()

mp program pRef (root : UInt64) init rInit step rStep

/-- A Core function of `pRef` by name. -/
def defOf (n : String) : FnDef :=
  ((Mod.coreDefs pRef).get? ("Millipede.Tests.RefExport." ++ n)).getD ⟨"", [], .unit, .atom (.lit ())⟩

/-- The library module `lib` exporting the functions `names` of `pRef`, with the reference views
of `bump` and `peek`. -/
def modLib (names : List String) : ModSrc :=
  let fns := names.map defOf
  { name := "lib", own := fns, exports := fns.map (·.name), imports := [], cImports := [], root := none,
    refs := Mod.refDefsOf pRef (Mod.coreDefs pRef) }

/-- The exports of `lib` that the root module imports. -/
def libNames : List String := ["bump", "peek", "sum2", "viaRefs", "triple", "second"]

/-- The root module of `pRef`, which imports `lib`'s functions `libNames` and declares `c_refs`. -/
def modRoot : ModSrc :=
  let lib := libNames.map defOf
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
-- `second` takes the address of a 16-byte copy, a slice parameter is recorded as a slice of 8-byte
-- cells and its hidden length as a word, and `triple` returns its result through the result pointer.
#guard ((do
    let out ← Mod.build {} (modLib ["sum2", "triple", "second"]) fun _ => none
    pure (out.exports.map fun (sg : Mod.Sig) => (sg.conv.kinds, sg.conv.sizes, sg.conv.ret))) |>.toOption) ==
      some [([.ref true], [16], .words), ([.word, .slice false], [0, 8], .words), ([.word], [0], .ptr)]

#guard (built ["setZ"]).toBool
/-- info: Except.error "module lib: the result, a `&mut` referent or a parameter copy of export Millipede.Tests.RefExport.setFirst has padding" -/
#guard_msgs in
#eval built ["setFirst"]

/-- The two modules compiled in order, the root against `lib`'s signatures, with `lib` compiled
from `m`. -/
def outsWith (m : ModSrc) : Except String (List Mod.Out) := do
  let a ← Mod.build {} m fun _ => none
  let r ← Mod.build {} modRoot fun n => a.exports.find? (·.name == n)
  pure [a, r]

/-- The object of the two modules for the system linker. -/
def objRef : Except String Compile.SysObject := do
  Mod.objectC (Mod.x64TgtC {}) (← outsWith (modLib libNames))

/-- The seeded bug: `lib` with `bump` and `peek` replaced by the callees by value that the front
makes of them without their reference views, so each reads the address its caller passes as the
value itself. -/
def objByValue : Except String Compile.SysObject := do
  let byValue ← Mod.front {} { modLib ["bump", "peek", "sum2"] with refs := [] }
  let s ← Mod.front {} (modLib libNames)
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

#guard objByValue.toBool

end Millipede.Tests.RefExport
