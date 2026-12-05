module

public import Millipede.Meta.EmitUnit
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# A call of a word function across modules

Module `Millipede.Tests.Sep.Cross.A` exports `f`, a function of one word, and the program's step
in module `Millipede.Tests.Sep.Cross` calls it, with the inliner kept off `f` so that the call stays
a call between modules. Tests/EmitModSep.lean writes the two modules as build units and builds them.
-/

namespace Millipede.Tests.Sep.Cross.A

/-- A word mixed with a constant, the function the program calls from another module. -/
mp def f (x : UInt64) : UInt64 := x *% 3 +% 1

end Millipede.Tests.Sep.Cross.A

namespace Millipede.Tests.Sep.Cross

open Millipede

/-- The root starts at 0. -/
mp def xInit : UInt64 := 0

/-- Mixes the root with `A.f`, a call into the other module. -/
mp def xStep (r : &mut UInt64) : Unit := do
  r := A.f r

mp program prog (root : UInt64) init xInit step xStep

end Millipede.Tests.Sep.Cross
