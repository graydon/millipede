module

public import Millipede.Meta.MpDef
public import Millipede.Top.ModFront
public import Millipede.Top.ModPlan
meta import Millipede.Meta.MpDef
meta import Millipede.Top.ModFront
meta import Millipede.Top.ModPlan

@[expose] public section

/-!
# Exports that separately compiled modules refuse

The front compiles every function of a library module as a callee by value, so the code of an
export with a reference parameter reads the address its caller passes as the value itself.
`Mod.build` therefore refuses an export whose recorded convention takes a reference parameter, here
`bump` with `&mut UInt64` and `peek` with `&UInt64`, or returns its result through memory, here
`triple`. Without that check the same module compiles and its signature records the references,
so a C caller that follows the signature would pass `bump` an address and read no update back.
-/

namespace Millipede.Tests.RefExport

open Millipede

set_option mp.autoSafe false

/-- Adds 5 to the word that `x` refers to. -/
mp def bump (x : &mut UInt64) : Unit := do
  x := x +% 5

/-- The word that `x` refers to, plus 1. -/
mp def peek (x : &UInt64) : UInt64 := x +% 1

/-- Three copies of a word, a result too large for the returned words. -/
mp def triple (x : UInt64) : UInt64 × UInt64 × UInt64 := ⟨x, ⟨x, x⟩⟩

/-- A word function, which crosses a module boundary. -/
mp def twice (x : UInt64) : UInt64 := x +% x

/-- The root starts at 0. -/
mp def rInit : UInt64 := 0

/-- Calls each function above, `bump` and `peek` with reference arguments. -/
mp def rStep (r : &mut UInt64) : Unit := do
  bump (&mut r)
  let t := triple r
  r := twice (peek (&r)) +% t.fst

mp program pRef (root : UInt64) init rInit step rStep

/-- A Core function of `pRef` by name. -/
def defOf (n : String) : FnDef :=
  ((Mod.coreDefs pRef).get? n).getD ⟨"", [], .unit, .atom (.lit ())⟩

/-- The library module `lib` exporting the functions `names` of `pRef`, with the reference views
of `bump` and `peek`. -/
def modLib (names : List String) : ModSrc :=
  let fns := names.map fun n => defOf ("Millipede.Tests.RefExport." ++ n)
  { name := "lib", own := fns, exports := fns.map (·.name), imports := [], cImports := [], root := none,
    refs := Mod.refDefsOf pRef (Mod.coreDefs pRef) }

/-- The module `lib` exporting `names`, compiled alone, or the refusal. -/
def built (names : List String) : Except String Unit :=
  (Mod.build {} (modLib names) fun _ => none).map fun _ => ()

/-- info: Except.error "module lib: export Millipede.Tests.RefExport.bump takes a reference parameter, which separately compiled modules do not support yet" -/
#guard_msgs in
#eval built ["bump"]

/-- info: Except.error "module lib: export Millipede.Tests.RefExport.peek takes a reference parameter, which separately compiled modules do not support yet" -/
#guard_msgs in
#eval built ["twice", "peek"]

/-- info: Except.error "module lib: export Millipede.Tests.RefExport.triple returns its result through memory, which separately compiled modules do not support yet" -/
#guard_msgs in
#eval built ["triple"]

-- A module of word functions compiles.
#guard (built ["twice"]).toBool

-- The seeded bug, the build without the check: the module of `bump` and `peek` compiles, and its
-- signatures record a writable and a read-only reference for code that takes values.
#guard ((do
    let out ← Mod.compile (Mod.x64Tgt {}) {} (← Mod.front {} (modLib ["bump", "peek"])) fun _ => none
    pure (out.exports.map fun (sg : Mod.Sig) => sg.conv.kinds)) |>.toOption) ==
      some ([[.ref true], [.ref false]] : List (List ParamKind))

end Millipede.Tests.RefExport
