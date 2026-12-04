module

public import Tests.Gen.Mid

@[expose] public section

/-!
# Generic functions across modules: the program

The program's step exits with `mid 1 + addN 3 0 + addN 7 0 + c_gen 10`, where `addN 3` is the
instance that `Tests/Gen/Mid.lean` calls as well, and the C function `c_gen` of Tests/cext/gen.c
calls the instances `addN` at 3 and `twiceN` at 2 by their C names. The status is
`9 + 3 + 7 + 27 = 46` when every call reaches the instance it names.
-/

namespace Millipede.Tests.Gen.Main

open Millipede.Tests.Gen

mp extern noreturn "exit" genExit (code : UInt64) : UInt64

/-- The C function of Tests/cext/gen.c, which returns `addN 3 x + twiceN 2 x`. -/
mp extern c "c_gen" cGen (x : UInt64) : UInt64
  cost 200
  stack 256

/-- The root starts at 0. -/
mp def gInit : UInt64 := 0

/-- Exits with `mid 1 + addN 3 0 + addN 7 0 + c_gen 10`. -/
mp def gStep (r : &mut UInt64) : Unit := do
  let v := Mid.mid 1 +% Lib.addN (n := 3) 0 +% Lib.addN (n := 7) 0 +% cGen 10
  let _x := genExit v
  ()

mp program prog (root : UInt64) init gInit step gStep

end Millipede.Tests.Gen.Main
