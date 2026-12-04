module

public import Tests.Sep.A
public import Tests.Sep.RefEntryPtr
public import Millipede.Top.Modules
public import Millipede.Top.ModFront
meta import Tests.Sep.A
meta import Tests.Sep.RefEntryPtr
meta import Millipede.Top.Modules
meta import Millipede.Top.ModFront

@[expose] public section

/-!
# Lent memory at the C boundary: the object for the contract probe

A program whose step calls `sum2` of `Tests/Sep/A.lean`, which reads a slice through a shared
reference, and `tri` of `Tests/Sep/RefEntryPtr.lean`, which increments a word through a `&mut`
reference and returns a three-word struct through the result pointer. The program is compiled as
one root module for the system linker, so the object holds the code of both functions, and
scripts/check/contract-check.sh calls that code from C with lent memory placed as the export
contract allows. The guards read the ranges that the recorded conventions lend: `sum2` the cells
its length counts, 8 bytes each, read-only, and `tri` the result's 24 bytes and the word, both writable.
-/

namespace Millipede.Tests.Contract.Probe

open Millipede

mp extern noreturn "exit" probeExit (code : UInt64) : UInt64

mp def probeInit : UInt64 := 0

set_option mp.autoSafe false in
mp def probeStep (r : &mut UInt64) : Unit := do
  let sl : Arr UInt64 4 := Vector.replicate 4 1
  let q := Tests.Sep.A.sum2 (&sl[0...<2])
  let mut x := r
  let t := Tests.Sep.RefEntryPtr.tri (&mut x)
  let _e := probeExit (q +% t.a +% x)
  ()

mp program pProbe (root : UInt64) init probeInit step probeStep

/-- The program as one root module. -/
def modRoot : ModSrc :=
  { name := "root", own := Mod.coreDefs pProbe, exports := [], imports := [],
    cImports := pProbe.cExts, root := some pProbe }

/-- The options of the compile: the optimiser leaves `sum2` and `tri` called, so the object holds
their code as functions. -/
def opts : Compile.Options :=
  { opt := { Opt.Config.all with
      noInline := ["Millipede.Tests.Sep.A.sum2", "Millipede.Tests.Sep.RefEntryPtr.tri"] } }

/-- The object of the root module for the system linker. -/
def obj : Except String Compile.SysObject := do
  Mod.objectC (Mod.x64TgtC opts) [← Mod.build opts modRoot fun _ => none]

#guard obj.isOk

/-- The reference callees of the step, `sum2` and `tri`. -/
def callees : List RefDef := probeStep.exp.refCalls

/-- The convention the signature records for the reference callee named `n`. -/
def convOf (n : String) : SigConv :=
  ((callees.find? (·.name == n)).map RefDef.conv).getD {}

-- `sum2` takes a slice and its length, here 2, and lends the two cells' 16 bytes read-only, and
-- nothing writable
#guard (convOf "Millipede.Tests.Sep.A.sum2").ranges [0x2000, 2] == [(0x2000, 16, false)]
#guard (convOf "Millipede.Tests.Sep.A.sum2").shared [0x2000, 2] == [(0x2000, 16)]
#guard (convOf "Millipede.Tests.Sep.A.sum2").lent [0x2000, 2] == []
-- `tri` lends the result's 24 bytes at the first word and the word at the second, both writable
#guard (convOf "Millipede.Tests.Sep.RefEntryPtr.tri").ranges [0x1000, 0x2000] ==
  [(0x1000, 24, true), (0x2000, 8, true)]
#guard (convOf "Millipede.Tests.Sep.RefEntryPtr.tri").shared [0x1000, 0x2000] == []

end Millipede.Tests.Contract.Probe
