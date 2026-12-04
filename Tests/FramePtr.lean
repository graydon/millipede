module

public import Millipede.Meta.MpDef
public import Millipede.Top.Modules
public import Millipede.Top.ModFront
meta import Millipede.Meta.MpDef
meta import Millipede.Top.Modules
meta import Millipede.Top.ModFront

@[expose] public section

/-!
# The frame-pointer chain across modules and C

Every x64 function keeps a frame record, so `rbp` chains each frame to its caller's. The program
`pFp` makes three nested calls across three separately compiled modules and C: `main`, in the root
module, calls `fpMid` of module `mid`, which calls `fpLeaf` of module `lib`, which calls the C
function `fp_probe`. scripts/check/fp-check.sh links the object of the three modules with
Tests/cext/fp.c by the system linker. There `fp_probe` walks the chain from its own frame to the
zero that `main` saved, which is four records, and the program exits with 15, while gdb's
backtrace from `fp_probe` lists `fpLeaf`, `fpMid` and `main`. With the prologue of `fpMid` replaced
by no-ops in the object, the walk finds three records and the program exits with 103.
-/

namespace Millipede.Tests.FramePtr

open Millipede

mp extern c "fp_probe" fpProbe (x : UInt64) : UInt64
  cost 400
  stack 16

mp extern noreturn "exit" fpExit (code : UInt64) : UInt64

mp def fpLeaf (x : UInt64) : UInt64 := fpProbe x +% 1

mp def fpMid (x : UInt64) : UInt64 := fpLeaf (x +% 2) +% 3

mp def fpInit : UInt64 := 0

mp def fpStep (r : &mut UInt64) : Unit := do
  let _x := fpExit (fpMid 5)
  ()

mp program pFp (root : UInt64) init fpInit step fpStep

/-- A Core function of `pFp` by name. -/
def defOf (n : String) : FnDef :=
  ((Mod.coreDefs pFp).get? n).getD ⟨"", [], .unit, .atom (.lit ())⟩

/-- `fpLeaf` and `fpMid` as Core functions. -/
def leafDef : FnDef := defOf "Millipede.Tests.FramePtr.fpLeaf"
def midDef : FnDef := defOf "Millipede.Tests.FramePtr.fpMid"

/-- The module `lib`: `fpLeaf`, which calls `fp_probe`. -/
def modLib : ModSrc :=
  { name := "lib", own := [leafDef], exports := [leafDef.name], imports := [],
    cImports := pFp.cExts, root := none }

/-- The module `mid`: `fpMid`, which calls `fpLeaf` of `lib`. -/
def modMid : ModSrc :=
  { name := "mid", own := [midDef], exports := [midDef.name], imports := [leafDef],
    cImports := pFp.cExts, root := none }

/-- The root module of `pFp`, which calls `fpMid` of `mid`. -/
def modRoot : ModSrc :=
  { name := "root", own := (Mod.coreDefs pFp).filter fun d => d.name != leafDef.name && d.name != midDef.name,
    exports := [], imports := [midDef], cImports := pFp.cExts, root := some pFp }

/-- The three modules compiled in order for the system linker, each against the signatures of the
modules it calls. -/
def outs : Except String (List Mod.Out) := do
  let a ← Mod.build {} modLib fun _ => none
  let b ← Mod.build {} modMid fun n => a.exports.find? (·.name == n)
  let r ← Mod.build {} modRoot fun n => b.exports.find? (·.name == n)
  pure [a, b, r]

/-- The object of the three modules for the system linker. -/
def obj : Except String Compile.SysObject := do Mod.objectC (Mod.x64TgtC {}) (← outs)

#guard obj.isOk

end Millipede.Tests.FramePtr
