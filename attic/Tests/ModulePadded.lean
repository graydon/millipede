module

public import Tests.Sep.Modular
public import Millipede.Meta.Emit
public import Millipede.Top.ModFront
meta import Tests.Sep.Modular
meta import Millipede.Meta.Emit
meta import Millipede.Top.ModFront

@[expose] public section

/-!
# Tests for the refusal of an export with a padded result

The suite splits the program of Tests/Sep/C.lean into modules with the function `sum2` of module A,
which module C calls, given a result type. A pair of a byte and a word has seven bytes of padding
after the byte, so `Mod.split` refuses it and names the module and the function. A pair of two
words has none, so the split succeeds. A split given no function table refuses, because it has no
result type to check. The check reads only exports, so when every function is in one module the
padded result of `sum2` splits. `Tests.splitCompile` of a program with an `mp def` that returns a byte
and a word, placed in a module of its own, refuses with the same message, and the program with a
word pair compiles. So does a function that returns a `Bool` in a module of its own, which the
program's step calls across modules, and so does the padded function in a module with the one
function that calls it. The check reads only results returned in words, so a function in a module
of its own whose padded result takes three words, and goes through a result pointer, compiles,
while the same function exported by a library module that `Mod.build` compiles on its own is
refused, because that module's export contract fixes every byte its call writes.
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
#guard (lowered.bind fun l => Mod.split (fun _ => "top") "top" "program" ⟨"", "", [], []⟩ l
  (table (.pair .u8 .u64) (0, 0))).isOk
#guard (lowered.toOption.map fun l => (Mod.exportNames modOfName "top" l).contains fname) = some true
#guard (lowered.toOption.map fun l => Mod.exportNames (fun _ => "top") "top" l) = some []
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

/-- Returns the word of `padded`'s result, so that `padded`'s result stays in its module. -/
mp def viaPadded (x : UInt64) : UInt64 := do
  let p := padded x
  p.2
/-- Adds the word of `viaPadded` to the root. -/
mp def hStep (r : &mut UInt64) : Unit := do
  let w := viaPadded r
  r := r +% w
  ()
mp program hProg (root : UInt64) init pInit step hStep

/-- A function whose result is one byte, which has no padding inside it. -/
mp def isThree (x : UInt64) : Bool := x == 3
/-- Adds one to the root when `isThree` holds of it. -/
mp def bStep (r : &mut UInt64) : Unit := do
  if isThree r then r := r +% 1 else r := r
  ()
mp program bProg (root : UInt64) init pInit step bStep

/-- A function whose three-word result has seven bytes of padding, which it returns through a
hidden result pointer. -/
mp def wide (x : UInt64) : UInt8 × (UInt64 × UInt64) := ⟨7, ⟨x, x⟩⟩
/-- Adds a word of `wide`'s result to the root. -/
mp def wStep (r : &mut UInt64) : Unit := do
  let p := wide r
  r := r +% p.2.1
  ()
mp program wProg (root : UInt64) init pInit step wStep

/-- Gives `padded` its own module. -/
def modOfPad (n : String) : String := if (n.splitOn "padded").length > 1 then "pad" else "top"

/-- The message of `Tests.splitCompile` of `prog` with the module assignment `modOf`, or `ok`. -/
def driverWith (prog : Program) (modOf : String → String) : String :=
  match Tests.splitCompile { opt := { noInline := Opt.noInlineOf prog modOf "top" fun _ => false } } modOf "top" [] prog x64Linux with
  | .ok _ => "ok"
  | .error e => e

/-- The message with `padded` in its own module. -/
def driver : String := driverWith pProg modOfPad

#guard driverWith qProg modOfPad = "ok"
/-- Gives `isThree` its own module. -/
def modOfBool (n : String) : String := if (n.splitOn "isThree").length > 1 then "pad" else "top"

#guard driverWith bProg modOfBool = "ok"
#guard driverWith wProg (fun n => if (n.splitOn "wide").length > 1 then "pad" else "top") = "ok"
/-- The options under which `driverWith` compiles `bProg`. -/
def bOpts : Compile.Options :=
  { opt := { noInline := Opt.noInlineOf bProg modOfBool "top" fun _ => false } }

#guard ((Compile.lowerAt (Mod.optimized bOpts x64Linux bProg)).toOption.map fun l =>
    (Mod.exportNames modOfBool "top" l).any fun n => modOfBool n == "pad") = some true
#guard driverWith hProg (fun n => if (n.splitOn "added").length > 1 then "pad" else "top") = "ok"
#guard driver = "module pad: the result of export Millipede.Tests.ModulePadded.padded has padding"

/-- `wide` as the one export of a library module compiled on its own. -/
def wideMod : ModSrc :=
  let d := ((Mod.coreDefs wProg).get? "Millipede.Tests.ModulePadded.wide").getD ⟨"", [], .unit, .atom (.lit ())⟩
  { name := "pad", own := [d], exports := [d.name], imports := [], cImports := [], root := none }

-- a module compiled on its own ends the export with a byte load and a word store that zero the seven
-- bytes of padding after the result's first byte
#guard (match Mod.build {} wideMod fun _ => none with
  | .ok _ => "ok" | .error e => e) = "ok"
#guard ((Mod.front {} wideMod).toOption.map fun s => (s.fns.map wideMod.padExitStores).flatten.length) == some 2

end Millipede.Tests.ModulePadded
