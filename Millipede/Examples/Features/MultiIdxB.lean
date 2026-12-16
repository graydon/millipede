module

public import Millipede.Examples.Features.MultiIdxA

/-!
# Indices, units and linearity across modules: a module that uses the types

`MultiIdxB` cycles a door, renews a token and computes a deadline with the functions of
`MultiIdxA`, whose bodies it does not see. Each refusal below is a door, a unit or a token of
`MultiIdxA` used against its declaration.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiIdx

open Millipede

public mp def cycle (h : UInt64) : UInt64 := finish (closeDoor (openDoor h))

public mp def renew (t : Tok) : Tok := mint (spend t +% 1)

public mp def deadline (now : Q ns) (timeout : Q us) requires timeout.val.toNat ≤ 18446744073709551 :
    Q ns := now +% usToNs timeout

/-- error: this expression has type Door DoorState.opened, but Door DoorState.closed is expected -/
#guard_msgs in
mp def wrongState (h : UInt64) : UInt64 := finish (openDoor h)

/-- error: the linear value of `t`, of type Millipede.Examples.MultiIdx.Tok, is never used -/
#guard_msgs in
mp def dropToken (t : Tok) : UInt64 := 0

/-- error: this expression has type Q ns, but Q us is expected -/
#guard_msgs in
mp def wrongUnit (t : Q ns) : Q ns := usToNs t

end Millipede.Examples.MultiIdx

mp unit
