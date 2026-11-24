import Tests.Sep.B

/-!
# Module compilation: the program

A reactor that counts its steps in the root and at the tenth exits with a status computed by the
functions of `Tests/Sep/B.lean` and `Tests/Sep/A.lean`. `scripts/modules-check.sh` writes its
module units with `#mp_emit_modules`, compiles the modules one at a time, links them and runs the
image on both targets against `#mp_compile`'s image of the same program.
-/

namespace Millipede.Tests.Sep.C

open Millipede.Tests.Sep

mp extern noreturn "exit" sepExit (code : UInt64) : UInt64

/-- The root starts at 0. -/
mp def cInit : UInt64 := 0

/-- Counts the steps, and at the tenth exits with the status `blend 10 + mix 2 + addN 5 0`. -/
mp def cStep (r : &mut UInt64) : Unit := do
  r := r +% 1
  if r == 10 then
    let v := B.blend r +% A.mix 2 +% A.addN (n := 5) 0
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
