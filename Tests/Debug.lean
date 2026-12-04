module

public import Millipede.Meta.MpDef
public import Millipede.Meta.DebugLines
public import Millipede.Top.ModFrontC
public import Millipede.Object.DebugObj
meta import Millipede.Meta.MpDef
meta import Millipede.Top.ModFrontC
meta import Millipede.Object.DebugObj

@[expose] public section

/-!
# Debug information for a module

The module of the program `pD` holds `bumpPt`, which adds to the field `x` of a `Pt`, and
`ptStep`, which calls it and exits with `x`, so the program exits with 42. Compiled without
inlining, both are functions of the module's object. `Mod.objectCDbg` writes the code object and a
debug object with a line for each function, from its `mp def`, and type entries for `Pt`.
scripts/check/debug-check.sh links the two objects, verifies the DWARF with `llvm-dwarfdump` and
has gdb stop at `Debug.lean:41` and print `p->y`, which must be 7.

Seeded bug, checked by hand: when a parameter's location names the register after the right one,
gdb reads `p` from `rsi` and prints `p->y` as 0, and the check fails.
-/

namespace Millipede.Tests.Debug

open Millipede

structure Pt where
  x : UInt64
  z : UInt8
  y : UInt64
deriving Data

mp extern noreturn "exit" dbgExit (code : UInt64) : UInt64

mp def ptInit : Pt := { x := 40, z := 1, y := 7 }

mp def bumpPt (p : &mut Pt) (d : UInt64) : Unit := do
  p.x := p.x +% d

mp def ptStep (p : &mut Pt) ensures True : Unit := do
  bumpPt (&mut p) 2
  let _x := dbgExit p.x
  ()

mp program pD (root : Pt) init ptInit step ptStep

/-- The source line of each function, from its `mp def`. -/
def lines : List (String × Nat) := debug_lines% [bumpPt, ptStep]

#guard lines == [("Millipede.Tests.Debug.bumpPt", 41), ("Millipede.Tests.Debug.ptStep", 44)]

def modD : ModSrc :=
  { name := "dbg", own := Mod.coreDefs pD, exports := [], imports := [],
    cImports := pD.cExts, root := some pD }

def outD : Except String Mod.Out := Mod.buildC { opt := Opt.Config.none } modD fun _ => none

/-- The type table: the two integer types of `Pt`'s fields, `Pt`, a pointer to it and an array of
four bytes. -/
def tys : List Debug.DTy :=
  [.base "unsigned long" 8 false, .base "unsigned char" 1 false,
   .struct "Pt" [("x", 0), ("z", 1), ("y", 0)], .ptr 2, .array 1 4]

-- The C layout of `Pt` in the type table agrees with its Millipede layout: 24 bytes, with `y` after
-- seven bytes of padding.
#guard ((Debug.layout #[] tys)[2]?).map (·.1) == some (Data.shape Pt).size
#guard Debug.fieldOffsets (Debug.layout #[] tys) [("x", 0), ("z", 1), ("y", 0)] == [0, 8, 16]

/-- The debug description of the module, with its source file relative to `dir`. `bumpPt` receives
`p` in `rdi` and `d` in `rsi`, and `ptStep` receives `p` in `rdi`. -/
def specD (dir : String) : Debug.DebugSpec :=
  { file := "Tests/Debug.lean", compDir := dir, tys, lines,
    params := [("Millipede.Tests.Debug.bumpPt", [⟨"p", 3, 5⟩, ⟨"d", 0, 4⟩]),
               ("Millipede.Tests.Debug.ptStep", [⟨"p", 3, 5⟩])] }

/-- The code object and the debug object of the module. -/
def objD (dir : String) : Except String (Compile.SysObject × ByteArray) := do
  Mod.objectCDbg (Mod.x64TgtC { opt := Opt.Config.none }) [← outD] (specD dir)

-- The line program of `bumpPt` sets its address, advances to line 41 and ends after its code.
#guard (Debug.fnLines ⟨"f", "f", 40, 41, [(0, 41)], []⟩).length == 3
#guard Debug.sleb (-2) == [0x7e] && Debug.sleb 26 == [26] && Debug.sleb 100 == [0xe4, 0] &&
  Debug.uleb 300 == [0xac, 2]

end Millipede.Tests.Debug
