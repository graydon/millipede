module

public import Millipede.Examples.Features.MultiCiteA

/-!
# A third module that restates a fact about another module's function

`MultiCiteH` defines no Millipede function. It passes on `MultiCiteA`'s fact `g_two` under a name
of its own, so that `MultiCiteB` can check that a fact about `g` from a module other than `g`'s
is refused just the same.
-/

namespace Millipede.Examples.MultiCiteH

open Millipede.Examples.MultiCite

/-- `MultiCiteA.g_two`, under this module's name. -/
public theorem g_two : g 2 = pure 7 := MultiCite.g_two

end Millipede.Examples.MultiCiteH
