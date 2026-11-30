module

public import Millipede.Meta.Emit
meta import Millipede.Meta.Emit

@[expose] public section

/-!
# Module compilation: the lowest module

The program of `Tests/Sep/C.lean` calls into this module directly and through
`Tests/Sep/B.lean`, and `scripts/modules-check.sh` compiles each of the three to its own object.
The script edits a copy of `mix` to show that a change of its body that keeps its signature leaves
the other modules' objects alone, and that a larger change makes the modules that call it compile
again. `addN` has an instance for each size, called from B and from C, and the program does not call
`extra`. `sum2` has a reference parameter, and the script edits C to pass it a slice in another
way, which leaves this module's object alone because the parameter's calling convention follows
from `sum2` alone. `keep` is declared `inline`, so its body is part of the module's interface and
the program's step may hold it inlined, while `mix`, called from B and C, stays called. An edit
of `mix` within the slack leaves this module's public part unchanged, so Lake would not rebuild B
and C, and so does an edit of the body of `sum2`, whose contract has binders that the body's
command introduces.
-/

namespace Millipede.Tests.Sep.A

/-- A step of a mixing function. -/
mp def mix (x : UInt64) : UInt64 := x *% 3 +% 7

/-- `mix` unfolded, which makes Lean generate its equation lemmas; their statements hold the body,
and the script checks that they stay out of the module's public part. -/
private theorem mix_unfolds (x : UInt64) : (mix x).run = (mix x).run + 0 := by
  simp [mix]

/-- Two mixed words, combined. -/
mp def twist (x y : UInt64) : UInt64 := mix x +% mix y *% 5

/-- A word unchanged, an `inline` function whose body the Core inliner may put into a caller of
another module. -/
mp def inline keep (x : UInt64) : UInt64 := x *% 1

/-- A function the program does not call, which the module's unit holds all the same. -/
mp def extra (x : UInt64) : UInt64 := x +% 100

/-- The first element of a slice plus twice the second, a function with a reference parameter. -/
mp def sum2 (s : &[UInt64; 4]) requires 2 ≤ s.len.toNat : UInt64 :=
  s[0] +% s[1] *% 2

section
variable (n : Nat)

/-- Adds the size `n`, a generic function whose instances share one name. -/
mp def addN (x : UInt64) : UInt64 := do
  let mut c := x
  for _ in 0...<n do
    c := c +% 1
  c
end

end Millipede.Tests.Sep.A
