module

public import Millipede.Meta.Emit
meta import Millipede.Meta.Emit

@[expose] public section

/-!
# Generic functions across modules: the defining module

This module defines two functions generic over a size `n`. It instantiates neither itself: the
modules of `Tests/Gen/Mid.lean` and `Tests/Gen/Main.lean` call instances of both, and the module
plan of their program emits every instance here, once, whatever the number of modules that call it.
-/

namespace Millipede.Tests.Gen.Lib

section
variable (n : Nat)

/-- Adds the size `n` to `x`, one at a time. -/
mp def addN (x : UInt64) : UInt64 := do
  let mut c := x
  for _ in 0...<n do
    c := c +% 1
  c

/-- Adds the size `n` to `x` twice, a generic function whose instances call instances of `addN`. -/
mp def twiceN (x : UInt64) : UInt64 := addN (n := n) (addN (n := n) x)

end

end Millipede.Tests.Gen.Lib
