module

public import Tests.Sep.B

@[expose] public section

/-!
# Module compilation: the program

A reactor that counts its steps in the root and at the tenth exits with a status computed by the
functions of `Tests/Sep/B.lean` and `Tests/Sep/A.lean`. `scripts/check/modules-check.sh` writes its
module units with `#mp_emit_modules`, compiles the modules one at a time, links them and runs the
image on both targets against `#mp_compile`'s image of the same program.
-/

namespace Millipede.Tests.Sep.C

open Millipede.Tests.Sep

mp extern noreturn "exit" sepExit (code : UInt64) : UInt64

/-- Passes a slice on to `A.sum2`, which the program calls only after an edit. -/
mp def fwd (s : &[UInt64; 4]) requires 2 ≤ s.len.toNat : UInt64 := A.sum2 (&s)

/-- The root starts at 0. -/
mp def cInit : UInt64 := 0

/-- Counts the steps, and at the tenth exits with the status `blend 10 + mix 2 + addN 5 0`, to which
`sum2` of a slice of ones, `keep 0` and `big 5` less 5 add nothing. -/
mp def cStep (r : &mut UInt64) : Unit := do
  r := r +% 1
  if r == 10 then
    let sl : Arr UInt64 4 := Vector.replicate 4 1
    let q := A.sum2 (&sl[0...<2])
    let v := B.blend r +% A.mix 2 +% A.addN (n := 5) 0 +% (q -% 3) +% A.keep 0 +% (A.big 5 -% 5)
    let _x := sepExit v
    ()
  else ()

mp program prog (root : UInt64) init cInit step cStep

/-- The exit status of the program, computed in Lean. -/
def expected : UInt64 :=
  let mix := fun (x : UInt64) => x * 3 + 7
  let twist := fun (x y : UInt64) => mix x + mix y * 5
  (twist 10 11 + mix 10 + 3 + mix 2 + 5) % 256

/-- info: 39 -/
#guard_msgs in
#eval expected

end Millipede.Tests.Sep.C
