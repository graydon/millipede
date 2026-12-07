module

public import Millipede.Tests.GhostA
open Millipede Millipede.Tests.Ghost

/-!
# Ghost data seen from another module

The functions here call those of `Millipede/Tests/GhostA.lean`, which they see only through
their declarations, and use the invariants of its types. `lastOr` reads the last word of a buffer
it is lent, so its call of `peek` is safe because the buffer's length is at most sixteen, and the
same invariant shows that the buffer's words fit the call. `pushTwo` pushes twice when two words
fit, through the contract of `push`, and `usePick` and `halve` build an `Idx8` and a `NonZero`
whose propositions hold.

A construction that breaks an invariant leaves its obligation unproved, as a partial operation
whose obligation fails does. `badIdx` builds an index of 9, `overfill` sets a buffer's length
beyond its capacity, and `badDivisor` builds a divisor of 0. A field of ghost data is not a value,
so a body that reads one is refused.
-/

set_option experimental.vcgen true

@[expose] public section

mp def lastOr (b : &Buf) : UInt64 := if 0 < b.len then peek (&b) (b.len - 1) else 0

mp def pushTwo (b : &mut Buf) : Unit := do
  if b.len + 2 ≤ b.cap then
    push (&mut b) 1
    push (&mut b) 2

mp def usePick (a : &(Arr UInt64 8)) : UInt64 := pick (&a) ⟨3⟩

mp def halve (x : UInt64) : UInt64 := divBy x ⟨2⟩

#check (lastOr.safe : lastOr.SafeGoal)
#check (pushTwo.safe : pushTwo.SafeGoal)
#check (pushTwo.contract : pushTwo.Contract)
#check (usePick.safe : usePick.SafeGoal)
#check (halve.contract : halve.Contract)

#guard_msgs (drop warning) in
mp def badIdx : Idx8 := ⟨9⟩

#guard_msgs (drop warning) in
mp def overfill (b : &mut Buf) : Unit := do
  b.len := b.cap + 1

#guard_msgs (drop warning) in
mp def badDivisor (x : UInt64) : UInt64 := divBy x ⟨0⟩

/--
error: Invalid field `spec`: The environment does not contain `Option.spec`, so it is not possible to project the field `spec` from an expression
  badIdx
of type `Option Idx8`
-/
#guard_msgs in
#check badIdx.spec

/-- error: Unknown constant `overfill.spec` -/
#guard_msgs in
#check overfill.spec

/-- error: Unknown constant `badDivisor.spec` -/
#guard_msgs in
#check badDivisor.spec

/--
error: the field `lenOk` of Millipede.Tests.Ghost.Buf is ghost data, a proposition that proofs use and a body does not read
-/
#guard_msgs in
mp def readGhost (b : &Buf) : Bool := b.lenOk

end
