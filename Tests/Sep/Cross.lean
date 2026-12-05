module

public import Millipede.Meta.EmitUnit
public import Tests.Sep.Modular
meta import Millipede.Meta.EmitUnit
meta import Tests.Sep.Modular

@[expose] public section

/-!
# A call of a word function across modules

Module `Millipede.Tests.Sep.Cross.A` exports `f`, a function of one word, and the program's step
in module `Millipede.Tests.Sep.Cross` calls it, with the inliner kept off `f` so that the call stays
a call between modules. The program splits into the two modules, each compiles, and the modules
link into an image that the ELF writer writes.
-/

namespace Millipede.Tests.Sep.Cross.A

/-- A word mixed with a constant, the function the program calls from another module. -/
mp def f (x : UInt64) : UInt64 := x *% 3 +% 1

end Millipede.Tests.Sep.Cross.A

namespace Millipede.Tests.Sep.Cross

open Millipede Millipede.Tests.Sep

/-- The root starts at 0. -/
mp def xInit : UInt64 := 0

/-- Mixes the root with `A.f`, a call into the other module. -/
mp def xStep (r : &mut UInt64) : Unit := do
  r := A.f r

mp program prog (root : UInt64) init xInit step xStep

/-- The default options with every function that another module calls kept from the inliner. -/
def opts : Compile.Options :=
  { opt := { noInline := Opt.noInlineOf prog Modular.modOfName "top" fun _ => false } }

/-- The program's modules. -/
def srcs : Except String (List Mod.Src) := Mod.driverSplit opts Modular.modOfName "top" [] prog x64Linux

/-- The compiled modules. -/
def outs : Except String (List Mod.Out) := do Mod.compileAll (Mod.x64Tgt opts) opts (← srcs)

-- The split, the compile, the link and the write succeed. The split gives three modules, `A`, the
-- step's module, which imports `f` from `A`, and the entry function's module `top`. With the
-- modules reversed, `Mod.linkImage` puts them in order and links them, and `Mod.linkInOrder`
-- refuses them at its order check.

/-- The modules with `A.f` exported as built from the declaration `exp` and imported as the
declaration `imp`. -/
def withDecls (exp imp : Mod.Decl) (os : List Mod.Out) : List Mod.Out :=
  os.map fun m => { m with
    expDecls := m.exports.map fun sg => if sg.name == "Millipede.Tests.Sep.Cross.A.f" then some exp else none,
    impDecls := m.imports.map fun sg => if sg.name == "Millipede.Tests.Sep.Cross.A.f" then some imp else none }

/-- The declaration of `A.f` with the hash `h`. -/
def declF (h : UInt64) : Mod.Decl := ⟨"Millipede.Tests.Sep.Cross.A.f", h⟩

-- The link compares declarations: when the importer took `A.f` to be the declaration its exporter
-- was built from the modules link, and when the hashes differ the link refuses them.

end Millipede.Tests.Sep.Cross
