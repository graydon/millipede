module

public import Tests.Sep.A
meta import Tests.Sep.A

@[expose] public section

/-!
# Module compilation: the middle module

This module calls the functions of `Tests/Sep/A.lean` and is called by the program of
`Tests/Sep/C.lean`.
-/

namespace Millipede.Tests.Sep.B

open Millipede.Tests.Sep.A

/-- A word blended from mixes of itself and its successor. -/
mp def blend (x : UInt64) : UInt64 := twist x (x +% 1) +% mix x +% addN (n := 3) 0

end Millipede.Tests.Sep.B
