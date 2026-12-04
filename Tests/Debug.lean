module

public import Millipede.Meta.MpDef
public import Millipede.Meta.DebugLines
public import Millipede.Meta.DebugTypes
public import Millipede.Top.ModFront
public import Millipede.Object.DebugImage
meta import Millipede.Meta.MpDef
meta import Millipede.Top.ModFront
meta import Millipede.Object.DebugImage

@[expose] public section

/-!
# Debug information for a module

The module of the program `pD` holds `bumpPt`, which adds to the field `x` of a `Pt`, and
`ptStep`, which calls it, adds to the field `z` and exits with `x`, so the program exits with 42.
Compiled without inlining, both are functions of the module's object. `Mod.objectCDbg` writes the
code object and a debug object with a line table, which maps each function's first instruction to
its `mp def` and each statement's code to the statement's line, and the type entries that
`debug_types%` derives from the functions' parameters: `Pt`, the structure `In` and the array of
bytes among its fields, and a pointer to `Pt`.
scripts/check/debug-check.sh links the two objects, verifies the DWARF with `llvm-dwarfdump`, has
gdb stop at the line of `bumpPt`'s `mp def` and print the fields of `*p`, has gdb run the
statements of `ptStep` and `bumpPt` in the order of their lines, and compares gdb's layout of `Pt`
with the layout that gcc gives the same C declarations. The program `pI` of the namespace `Own`
calls no C function, so Millipede's linker links it, and `Mod.linkDbg` writes its debug file, on
which debug-check.sh runs the same gdb checks.

`objD` takes a seeded bug, which `debug-check.sh --selftest` checks is caught: `regs` names the
register after the right one in each parameter's location, so gdb reads `p` from `rsi` and prints
`p->y` as 0, `lines` moves each node's line one node later, so the breakpoint of the call of
`bumpPt` falls after the call, and `fields` lays out each structure without padding.
-/

namespace Millipede.Tests.Debug

open Millipede

structure In where
  a : UInt8
  b : UInt64
deriving Data

structure Pt where
  x : UInt64
  z : UInt8
  y : UInt64
  inner : In
  tag : Arr UInt8 3
deriving Data

mp extern noreturn "exit" dbgExit (code : UInt64) : UInt64

mp def ptInit : Pt := { x := 40, z := 1, y := 7, inner := { a := 5, b := 6 }, tag := #v[1, 2, 3] }

mp def bumpPt (p : &mut Pt) (d : UInt64) : Unit := do
  p.x := p.x +% d

mp def ptStep (p : &mut Pt) ensures True : Unit := do
  bumpPt (&mut p) 2
  p.z := p.z +% 1
  let _x := dbgExit p.x
  ()

mp program pD (root : Pt) init ptInit step ptStep

/-- The lines of each function: of its `mp def` and of each node of its body. -/
def lines : List Debug.FnLines := debug_lines% [bumpPt, ptStep]

#guard lines.map (·.line) == [58, 61]

def modD : ModSrc :=
  { name := "dbg", own := Mod.coreDefs pD, exports := [], imports := [],
    cImports := pD.cExts, root := some pD }

def outD : Except String Mod.Out := Mod.build { opt := Opt.Config.none } modD fun _ => none

/-- The type table and the register parameters of the module's functions. -/
def types : Debug.SrcTypes := debug_types% [bumpPt, ptStep]

-- `Pt` has the layout that the compiled code uses: `y` after seven bytes of padding, and `inner`,
-- whose `b` is 8-aligned, before the three bytes of `tag` and five bytes of tail padding.
#guard (types.tys.filterMap fun | .struct n size fs => some (n, size, fs.map (·.offset)) | _ => none)
  == [("In", 16, [0, 8]), ("Pt", 48, [0, 8, 16, 24, 40])]
#guard types.params.map (·.2.map fun p => (p.name, p.reg)) == [[("p", 5), ("d", 4)], [("p", 5)]]

/-- The debug description of the module, with its source file relative to `dir`. -/
def specD (dir : String) : Debug.DebugSpec :=
  { file := "Tests/Debug.lean", compDir := dir, tys := types.tys, lines, params := types.params }

/-- The selected code of the module's functions. -/
def codeD : Except String (List Debug.FnCode) :=
  (·.2) <$> Mod.buildDbg { opt := Opt.Config.none } modD fun _ => none

/-- The lines of the rows of each function's line table. -/
def rowLines : List (String × List Nat) :=
  match codeD with
  | .ok code => lines.filterMap fun fl =>
    (code.find? (·.sym == fl.sym)).map fun fc => (fl.sym, (Debug.rowsOf fl fc).map (·.2))
  | .error _ => []

-- Each node of a function's term has a tick in its selected code, so the line table places every
-- statement: `bumpPt` starts on its command's line 58 and runs its one statement on line 59, and
-- `ptStep` runs its statements on lines 62 to 64.
#guard rowLines == [("Millipede.Tests.Debug.bumpPt", [58, 59]),
  ("Millipede.Tests.Debug.ptStep", [61, 62, 63, 64])]

/-- The lines `ls` with a seeded bug `bug`: with `"lines"` the node lines of each function move
one node later. -/
def seedLines (bug : String) (ls : List Debug.FnLines) : List Debug.FnLines :=
  if bug == "lines" then ls.map fun fl => { fl with nodes := 0 :: fl.nodes.dropLast } else ls

/-- The parameters `ps` with a seeded bug `bug`: with `"regs"` each parameter's location names the
register after the right one. -/
def seedParams (bug : String) (ps : List (String × List Debug.DParam)) :
    List (String × List Debug.DParam) :=
  if bug == "regs" then ps.map fun (f, l) => (f, l.map fun p => { p with reg := p.reg - 1 }) else ps

/-- The size of entry `i` of the type table `tys`, looking `fuel` entries deep. -/
def tySize (tys : List Debug.DTy) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i => match tys[i]? with
    | some (.base _ n _) => n
    | some (.struct _ n _) => n
    | some (.array e n) => n * tySize tys fuel e
    | some (.ptr _) => 8
    | none => 0

/-- The type table `tys` with a seeded bug `bug`: with `"fields"` each structure's fields follow
one another without padding. -/
def seedTys (bug : String) (tys : List Debug.DTy) : List Debug.DTy :=
  if bug == "fields" then tys.map fun
    | .struct n size fs => .struct n size (fs.foldl (fun (acc : List Debug.DField × Nat) f =>
        (acc.1 ++ [{ f with offset := acc.2 }], acc.2 + tySize tys tys.length f.ty)) ([], 0)).1
    | t => t
  else tys

/-- The code object and the debug object of the module, with the seeded bug `bug`, or none when
`bug` is empty. -/
def objD (dir : String) (bug : String := "") : Except String (Compile.SysObject × ByteArray) := do
  let (out, code) ← Mod.buildDbg { opt := Opt.Config.none } modD fun _ => none
  let spec := specD dir
  Mod.objectCDbg (Mod.x64TgtC { opt := Opt.Config.none }) [out]
    { spec with code, lines := seedLines bug spec.lines, params := seedParams bug spec.params,
                 tys := seedTys bug spec.tys }

-- The line program of `bumpPt` sets its address, advances to line 41 and ends after its code.
#guard (Debug.fnLines ⟨"f", "f", 40, 41, [(0, 41)], []⟩).length == 3
#guard Debug.sleb (-2) == [0x7e] && Debug.sleb 26 == [26] && Debug.sleb 100 == [0xe4, 0] &&
  Debug.uleb 300 == [0xac, 2]



/-! ## A program linked by Millipede's linker -/

namespace Own

/-- The step of `pI`, which calls `bumpPt` and adds to `z`. A program of Millipede's linker calls
no C function, so after its step the program stops in a loop of its own. -/
mp def ptStepI (p : &mut Pt) ensures True : Unit := do
  bumpPt (&mut p) 2
  p.z := p.z +% 1

mp program pI (root : Pt) init ptInit step ptStepI

def modI : ModSrc :=
  { name := "dbgi", own := Mod.coreDefs pI, exports := [], imports := [], cImports := [],
    root := some pI }

/-- The lines, the types and the register parameters of `pI`'s functions. -/
def linesI : List Debug.FnLines := debug_lines% [bumpPt, ptStepI]
def typesI : Debug.SrcTypes := debug_types% [bumpPt, ptStepI]

/-- The executable file of `pI` that Millipede's linker writes and its debug file, with the seeded
bug `bug` of `objD`. -/
def imgI (dir : String) (bug : String := "") : Except String (List UInt8 × ByteArray) := do
  let T := Mod.x64Tgt { opt := Opt.Config.none }
  let (out, code) ← Mod.buildDbg { opt := Opt.Config.none } modI fun _ => none
  let (img, dbg) ← Mod.linkDbg T [out]
    { file := "Tests/Debug.lean", compDir := dir, code, lines := seedLines bug linesI,
      tys := seedTys bug typesI.tys, params := seedParams bug typesI.params }
  pure (← T.target.fmt.write img, dbg)

end Own
end Millipede.Tests.Debug
