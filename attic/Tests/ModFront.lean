module

public import Millipede.Top.ModFront
public import Tests.Sep.Cross
meta import Millipede.Top.ModFront
meta import Tests.Sep.Cross

@[expose] public section

/-!
# Modules compiled one at a time from their own sources

The program of `Tests.Sep.Cross` calls `f` of module `A`. Here `A` is compiled alone from its own
function, and the root module is compiled alone from the program and the interface definition of
`f`, against the signature that `A`'s compile records. The two outputs link into an image.
-/

namespace Millipede.Tests.ModFront

open Millipede Millipede.Tests.Sep

/-- `A.f` as a Core function. -/
def fDef : FnDef := ((Mod.coreDefs Cross.prog).get? "Millipede.Tests.Sep.Cross.A.f").getD ⟨"", [], .unit, .atom (.lit ())⟩

/-- Module `A`: the function `f`, exported, and no root. -/
def modA : ModSrc :=
  { name := "A", own := [fDef], exports := [fDef.name], imports := [], cImports := [], root := none }

/-- The root module: the program and its step function, which imports `f`. -/
def modRoot : ModSrc :=
  { name := "root", own := (Mod.coreDefs Cross.prog).filter (·.name != fDef.name), exports := [], imports := [fDef], cImports := [], root := some Cross.prog }

/-- The two modules compiled in order under options `o`, each against the signatures of the ones
before it. -/
def outsWith (o : Compile.Options) : Except String (List Mod.Out) := do
  let a ← Mod.build o modA fun _ => none
  let r ← Mod.build o modRoot fun n => a.exports.find? (·.name == n)
  pure [a, r]

/-- The two modules compiled under the default options. -/
def outs : Except String (List Mod.Out) := outsWith {}

-- Both modules compile alone, the root module imports `f`, and the outputs link into an image.
/-- info: [true, true, true] -/
#guard_msgs in
#eval [outs.toBool, (outs.map fun os => os.any (·.imports.any (·.name == fDef.name))).toOption == some true,
  (do Mod.linkImage (Mod.x64Tgt {}) (← outs)).toBool]


-- The root module compiled without `A`'s signature is refused, since it cannot call `f`.
/-- info: false -/
#guard_msgs in
#eval (Mod.build {} modRoot fun _ => none).toBool

-- A module that exports a name it does not define is refused.
/-- info: false -/
#guard_msgs in
#eval (Mod.build {} { modA with exports := ["g"] } fun _ => none).toBool

-- A module with an own function of the name of one of its interface definitions is refused by the
-- front's check of its names, so a name it calls means one function; the unit itself splits.
/-- info: (true, false) -/
#guard_msgs in
#eval ((Mod.frontUnit {} { modRoot with own := fDef :: modRoot.own }).toBool,
  (Mod.front {} { modRoot with own := fDef :: modRoot.own }).toBool)

/-- The two modules compiled with the declarations `da` recorded for `f` in `A` and `dr` in the
root module, and linked. -/
def linkDecls (da dr : Mod.Decl) : Except String Image := do
  let a ← Mod.build {} { modA with decls := [(fDef.name, da)] } fun _ => none
  let r ← Mod.build {} { modRoot with decls := [(fDef.name, dr)] } fun n => a.exports.find? (·.name == n)
  Mod.linkImage (Mod.x64Tgt {}) [a, r]

-- The link accepts an import built against the declaration its exporter was built from, and
-- refuses one built against a declaration of another hash.
#guard (linkDecls ⟨"A.f", 1⟩ ⟨"A.f", 1⟩).toBool
#guard !(linkDecls ⟨"A.f", 1⟩ ⟨"A.f", 2⟩).toBool

/-- The signatures of `A`'s exports with a recorded stack of no bytes. -/
def zeroStack : Except String (String → Option Mod.Sig) := do
  let a ← Mod.build {} modA fun _ => none
  pure fun n => (a.exports.find? (·.name == n)).map ({ · with stack := 0 })

-- The root module is refused against a signature of `f` whose recorded stack does not hold the
-- block that a call of `f` pushes, which the compile of its unit alone would accept.
#guard !(do Mod.build {} modRoot (← zeroStack)).toBool
#guard (do Mod.compile (Mod.x64Tgt {}) {} (← Mod.front {} modRoot) (← zeroStack)).toBool

-- `A`'s signature of `f` records `f`'s convention, one word parameter and the result in words, and
-- a signature file keeps it, as it keeps a reference parameter's kind and a result through memory.
#guard (do let a ← Mod.build {} modA fun _ => none
           pure (a.exports.map (fun (sg : Mod.Sig) => (sg.kinds, sg.ret)) ==
             [(fDef.params.map fun _ => ParamKind.word, RetWay.words)])) ==
  .ok true
#guard (do let a ← Mod.build {} modA fun _ => none
           let sgs := a.exports.map fun (sg : Mod.Sig) =>
             { sg with kinds := [.ref true, .slice false, .word], sizes := [16, 1, 0], ret := .ptr, resSize := 24 }
           pure (match ModuleFile.readSigs (ModuleFile.writeSigs sgs) with
             | .ok r => r == sgs
             | .error _ => false)) == .ok true

-- A call lends a function the result's bytes at the hidden first word and each `&mut` referent at
-- its parameter's word, which C passes last parameter first; a function by value is lent nothing.
#guard ({ kinds := [.ref true, .word], sizes := [16, 0], ret := .ptr, resSize := 24 } : SigConv).lent
  [100, 7, 200] == [(100, 24), (200, 16)]
#guard ({ kinds := [.slice true, .ref false], sizes := [4, 8] } : SigConv).lent [300, 40, 5] == [(40, 20)]
#guard fDef.conv.lent [1, 2, 3] == []

end Millipede.Tests.ModFront
