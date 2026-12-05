module

public import Millipede.Meta.MpDef
meta import Millipede.Meta.MpDef

@[expose] public section

/-!
# Functions with reference parameters

The module `lib` of this file defines `bump`, which adds 5 to the word its `&mut` parameter refers
to, `peek`, which reads a struct through a shared reference, `sum2`, which reads two cells of a
slice, the word function `viaRefs`, which calls all three, `triple`, whose result comes back through
a result pointer, and `second`, whose struct parameter arrives as the address of a copy that its
caller makes. `setZ` writes a `&mut` referent with padding at fixed offsets, and `setFirst` a slice
of padded cells. The root of `pRef` calls them and the C function `c_refs`. Tests/ModSrcL.lean and
Tests/IfaceLink.lean compile `bump` as a module's export.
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

end Millipede.Tests.RefExport
