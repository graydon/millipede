module

public import Millipede.Examples.Features.MultiIdxB

/-!
# Indices, units and linearity across modules: a module two imports away

`MultiIdxC` calls the functions of `MultiIdxB` and `MultiIdxA` at their types, which every module
computes alike from the indices `MultiIdxA` declares, and refuses a token of `MultiIdxA` used
twice.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiIdx

open Millipede

mp def twoCycles (h : UInt64) : UInt64 := cycle h +% cycle (h +% 1)

mp def renewTwice (n : UInt64) : UInt64 := spend (renew (renew (mint n)))

mp def lateBy (now : Q ns) (timeout : Q us) requires timeout.val.toNat ≤ 18446744073709551 :
    Q ns := deadline now timeout

#check (twoCycles.safe : twoCycles.SafeGoal)
#check (renewTwice.safe : renewTwice.SafeGoal)

/-- error: `t` is used after it was moved -/
#guard_msgs in
mp def spendTwice (t : Tok) : UInt64 := spend t +% spend t

end Millipede.Examples.MultiIdx

mp unit
