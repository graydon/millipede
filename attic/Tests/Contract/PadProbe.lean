module

public import Examples.Httpd.InBuf
public import Millipede.Top.Modules
public import Millipede.Top.ModFront
public import Millipede.Top.ModPlan
public import Millipede.Compile.LowerPadCanon
meta import Examples.Httpd.InBuf
meta import Millipede.Top.Modules
meta import Millipede.Top.ModFront
meta import Millipede.Top.ModPlan
meta import Millipede.Compile.LowerPadCanon

@[expose] public section

/-!
# Padding bytes at the C boundary: the object for the padding probe

A program whose step calls functions that write a struct with padding into memory their caller
lends: `InBuf.compact` and `InBuf.new` of `Examples/Httpd/InBuf.lean` at capacity 16 (an array of
16 bytes, two words and a final byte, so 7 bytes of padding), and three functions of a struct
`Pad3` of two words and a byte that write it whole through a `&mut` reference, return it through
the result pointer, or swap two of them. The five functions are the exports of a library module
compiled alone, so each ends with the stores that zero the padding it leaves in its caller's
memory, and scripts/check/padding-check.sh calls them from C with the lent bytes and the stack
below the caller filled with different patterns, and records the bytes each call leaves there.
-/

namespace Millipede.Tests.Contract.PadProbe

open Millipede Httpd

/-- Two words and a byte: 17 value bytes in 24, so 7 bytes of padding at offsets 17 to 23. -/
structure Pad3 where
  a : UInt64
  b : UInt64
  c : UInt8
deriving Data

mp extern noreturn "exit" padExit (code : UInt64) : UInt64

mp def padInit : UInt64 := 0

set_option mp.autoSafe false in
/-- Write the referent whole: a new struct built from its fields. -/
mp def padSet (p : &mut Pad3) : Unit := do
  p := { a := p.a +% 1, b := p.b, c := 7 }

set_option mp.autoSafe false in
/-- A padded result, which comes back through the result pointer. -/
mp def padMk (x : UInt64) : Pad3 :=
  { a := x, b := x +% 1, c := 9 }

set_option mp.autoSafe false in
/-- Swap two referents through a local copy. -/
mp def padSwap (p : &mut Pad3) (q : &mut Pad3) : Unit := do
  let t := p
  p := q
  q := t

set_option mp.autoSafe false in
mp def padStep (r : &mut UInt64) : Unit := do
  let mut b : InBuf 16 := InBuf.new
  InBuf.compact (&mut b)
  let mut x := padMk r
  let mut y := padMk (r +% 5)
  padSet (&mut x)
  padSwap (&mut x) (&mut y)
  let _e := padExit (x.a +% y.a +% b.len)
  ()

mp program pPad (root : UInt64) init padInit step padStep

/-- The table names of the probed functions. -/
def probed : List String :=
  ["Millipede.Tests.Contract.PadProbe.padSet", "Millipede.Tests.Contract.PadProbe.padMk",
    "Millipede.Tests.Contract.PadProbe.padSwap", "Httpd.InBuf.compact$16", "Httpd.InBuf.new$16"]

/-- The probed functions as the exports of a library module `lib`, with the reference views of
those that take references. The program's step stays in the root module, because a module may not
call an export whose exit stores zero padding. -/
def modLib : ModSrc :=
  { name := "lib", own := (Mod.coreDefs pPad).filter (probed.contains ·.name), exports := probed, imports := [],
    cImports := pPad.cExts, root := none, refs := Mod.refDefsOf pPad (Mod.coreDefs pPad) }

/-- The options of the compile: the optimiser leaves the probed functions called. -/
def opts : Compile.Options :=
  { opt := { Opt.Config.all with
      noInline := probed } }

/-- The root module of `pPad`, which imports the probed functions from `lib`. -/
def modRoot : ModSrc :=
  let lib := (Mod.coreDefs pPad).filter (probed.contains ·.name)
  { name := "root", own := (Mod.coreDefs pPad).filter (!probed.contains ·.name), exports := [],
    imports := lib, cImports := pPad.cExts, root := some pPad, refs := Mod.refDefsOf pPad (Mod.coreDefs pPad) }

/-- The object of the two modules for the system linker, the root compiled against `lib`'s
signatures. -/
def obj : Except String Compile.SysObject := do
  let a ← Mod.build opts modLib fun _ => none
  let r ← Mod.build opts modRoot fun n => a.exports.find? (·.name == n)
  Mod.objectC (Mod.x64TgtC opts) [a, r]

#guard obj.isOk

/-- The padding positions of `Pad3` and `InBuf 16`, as `0`/`1` per byte, which the check compares
with the bytes that differ between placements. -/
def masks : List (String × String) :=
  let m := fun (s : Shape) => String.ofList ((Shape.padBits s).map fun b => if b then '1' else '0')
  [("Pad3", m (Data.shape Pad3)), ("InBuf", m (Data.shape (InBuf 16)))]

#guard masks == [("Pad3", "000000000000000001111111"),
  ("InBuf", "0000000000000000000000000000000001111111")]

end Millipede.Tests.Contract.PadProbe
