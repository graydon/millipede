module

public import Tests.Sep.Modular
public import Millipede.Meta.Emit
meta import Tests.Sep.Modular
meta import Millipede.Meta.Emit

@[expose] public section

/-!
# Tests for the refusal of an export with a padded result

The suite splits the program of Tests/Sep/C.lean into modules with the function `sum2` of module A
given a result type. A pair of a byte and a word has seven bytes of padding after the byte, so
`Mod.split` refuses it and names the module and the function. A pair of two words has none, so the
split succeeds. A split given no function table refuses, because it has no result type to check.
`compileModular` of a program with an `mp def` that returns a byte and a word, placed in a module
of its own, refuses with the same message, and the program with a word pair compiles.
-/

namespace Millipede.Tests.ModulePadded

open Millipede Millipede.Tests.Sep.Modular

/-- The lowered program of Tests/Sep/C.lean. -/
def lowered : Except String Compile.Lowered := Compile.lowerAt Sep.C.prog

/-- The name of a function of module A. -/
def fname : String := "Millipede.Tests.Sep.A.sum2"

/-- A table that defines `fname` with result type `t`. -/
def table (t : Ty) (v : t.carrier) : FnTable := ⟨fname, [], t, .atom (.lit v)⟩ :: Mod.coreDefs Sep.C.prog

/-- The split of the program with `fname` returning `t`. -/
def splitWith (t : Ty) (v : t.carrier) : Except String (List Mod.Src) :=
  lowered.bind fun l => Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l (table t v)

/-- The message of a refused split, and `ok` for a split that succeeds. -/
def outcome (t : Ty) (v : t.carrier) : String :=
  match splitWith t v with
  | .ok _ => "ok"
  | .error e => e

#guard outcome (.pair .u8 .u64) (0, 0) =
  s!"module {modOfName fname}: the result of export {fname} has padding"
#guard outcome (.pair .u64 .u64) (0, 0) = "ok"
#guard outcome .u64 0 = "ok"
#guard outcome (.pair .u64 .u8) (0, 0) = s!"module {modOfName fname}: the result of export {fname} has padding"
#guard (lowered.bind fun l => Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l (Mod.coreDefs Sep.C.prog)).isOk
#guard (lowered.bind fun l => Mod.split modOfName "top" "program" ⟨"", "", [], []⟩ l).toOption.isNone

/-- A function whose result has seven bytes of padding. -/
mp def padded (x : UInt64) : UInt8 × UInt64 := ⟨7, x⟩
/-- A function whose result has none. -/
mp def plain (x : UInt64) : UInt64 × UInt64 := ⟨x, x⟩
/-- The root starts at 0. -/
mp def pInit : UInt64 := 0
/-- Adds the words of both functions' results to the root. -/
mp def pStep (r : &mut UInt64) : Unit := do
  let p := padded r
  let q := plain r
  r := r +% p.2 +% q.1
  ()
mp program pProg (root : UInt64) init pInit step pStep
/-- Adds the first word of `plain`'s result to the root. -/
mp def qStep (r : &mut UInt64) : Unit := do
  let q := plain r
  r := r +% q.1
  ()
mp program qProg (root : UInt64) init pInit step qStep

/-- Gives `padded` its own module. -/
def modOfPad (n : String) : String := if (n.splitOn "padded").length > 1 then "pad" else "top"

/-- The message of `compileModular` of `prog` with the module assignment `modOf`, or `ok`. -/
def driverWith (prog : Program) (modOf : String → String) : String :=
  match compileModular { opt := { noInline := Opt.noInlineOf prog modOf "top" fun _ => false } } modOf "top" [] prog x64Linux with
  | .ok _ => "ok"
  | .error e => e

/-- The message with `padded` in its own module. -/
def driver : String := driverWith pProg modOfPad

#guard driverWith qProg modOfPad = "ok"
#guard driver = "module pad: the result of export Millipede.Tests.ModulePadded.padded has padding"

end Millipede.Tests.ModulePadded
