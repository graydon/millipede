import Millipede.Meta.Emit

/-!
# Module compilation: the lowest module

The program of `Tests/Sep/C.lean` calls into this module directly and through
`Tests/Sep/B.lean`, and `scripts/modules-check.sh` compiles each of the three to its own object.
The script edits a copy of `mix` to show that a change of its body that keeps its signature leaves
the other modules' objects alone, and that a larger change makes the modules that call it compile
again.
-/

namespace Millipede.Tests.Sep.A

/-- A step of a mixing function. -/
mp def mix (x : UInt64) : UInt64 := x * 3 + 7

/-- Two mixed words, combined. -/
mp def twist (x y : UInt64) : UInt64 := mix x + mix y * 5

end Millipede.Tests.Sep.A
