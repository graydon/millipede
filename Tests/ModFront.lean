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

end Millipede.Tests.ModFront

namespace Millipede.Tests.ModFront

/-- Each import of the root module is `A`'s exported function itself, which a module emitter can
prove per import when it writes the modules, so the link's sources fit together in Lean. -/
theorem imports_resolve : ∀ f ∈ modRoot.imports, modA.own.get? f.name = some f ∧ f.name ∈ modA.exports := by
  simp [modRoot, modA, FnTable.get?]

end Millipede.Tests.ModFront
