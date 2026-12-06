module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
open Millipede

/-!
# Tests of the Core statements of generic functions

`fillAll` is generic over a type `T` and a size `n`, and `zero` and `wrong` over a size. `mp def`
states their Core statements for every value of their parameters, about the Core term of the
instance at those values, and proves `denote_eq`, `safe` and `contract` of `fillAll` and `zero`.
The postcondition of `wrong` is false, so its specification and contract stay open, while its
safety is proved. `useZero` calls `zero` at length 4 and cites `zero`'s statements, spec and
agreement at that instance, so all its theorems are proved. `misuse` claims a postcondition that
`zero`'s contract at the instance does not give, so its specification and contract stay open.
`#mp_open` lists exactly these open theorems, and the guard at the end fails when
`Core.Generic.argsFit` lets a type parameter stand for a reference.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Tests.MetaGeneric

-- the type of the elements of an array
variable {T : Type}
-- the length of an array
variable {n : Nat}

mp def fillAll (a : &mut (Arr T n)) (x : T) : Unit := do
  for i in 0...<n do
    a[i] := x

mp def zero (a : &(Arr UInt64 n)) ensures result = 0 : UInt64 := 0

#guard_msgs (drop warning) in
mp def wrong (a : &(Arr UInt64 n)) ensures result = 1 : UInt64 := 0

#guard_msgs (drop warning) in
mp def useZero (a : &(Arr UInt64 4)) ensures result = 0 : UInt64 := zero (&a)

#guard_msgs (drop warning) in
mp def misuse (a : &(Arr UInt64 4)) ensures result = 1 : UInt64 := zero (&a)

/-- The statement of `zero.denote_eq` at the instance of length 4: the meaning of that instance's
Core term agrees with `zero` at length 4, which is what a caller of the instance cites. -/
example (width : Core.Width) (env : Core.Env) (oracle : Oracle) :
    zero.Agrees (n := 4) (Core.Fn.meaning ⟨width, env, oracle⟩
      (Core.Fn.inst (Core.Generic.instanceSymbol "Millipede.Tests.MetaGeneric.zero" [.size 4])
        [.size 4] zero.core)) :=
  zero.denote_eq (n := 4) (by decide) width env oracle

/-- The safety of `fillAll` at bytes and length 16. -/
example (width : Core.Width) :
    Core.Fn.Safe (Core.Fn.inst (Core.Generic.instanceSymbol "Millipede.Tests.MetaGeneric.fillAll"
        [.type .u8, .size 16]) [.type .u8, .size 16] fillAll.core)
      width fillAll.specs (fillAll.coreSpec (T := UInt8) (n := 16)) :=
  fillAll.safe (T := UInt8) (n := 16) (by decide) (by decide) width

/--
info: Millipede.Tests.MetaGeneric.wrong: [Millipede.Tests.MetaGeneric.wrong.spec, Millipede.Tests.MetaGeneric.wrong.contract]
Millipede.Tests.MetaGeneric.misuse: [Millipede.Tests.MetaGeneric.misuse.spec,
 Millipede.Tests.MetaGeneric.misuse.contract]
-/
#guard_msgs in
#mp_open

-- a type parameter stands for a type passed by value
#guard !Core.Generic.argsFit [.type "T"] [.type (.ref false .u64)]
#guard Core.Generic.argsFit [.type "T"] [.type (.arr .u64 4)]

end Millipede.Tests.MetaGeneric
