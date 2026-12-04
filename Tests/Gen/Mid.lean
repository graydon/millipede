module

public import Tests.Gen.Lib

@[expose] public section

/-!
# Generic functions across modules: a client module

This module calls the instances `addN` at 3 and `twiceN` at 2 of the generic functions of
`Tests/Gen/Lib.lean`, which the program of `Tests/Gen/Main.lean` reaches through `mid`.
-/

namespace Millipede.Tests.Gen.Mid

open Millipede.Tests.Gen.Lib

/-- `x + 3` plus `x + 4`, through two instances of the defining module's generic functions. -/
mp def mid (x : UInt64) : UInt64 := addN (n := 3) x +% twiceN (n := 2) x

end Millipede.Tests.Gen.Mid
