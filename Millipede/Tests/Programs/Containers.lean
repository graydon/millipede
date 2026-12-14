module

public import Millipede.Lib.Ring
public import Millipede.Lib.SortedVec

/-!
# Tests of the containers

Each function here calls the containers of `Millipede/Lib/` at concrete arguments, and its
postcondition follows from their contracts on lists alone, so `mp def` proves it with no proof
written: a value pushed on a `Vec` is the value popped, a `Ring` gives its values back in the order
they went in, and a key inserted in a `SortedVec` is found. `badFifo` claims that a ring gives back
the value pushed last, which its contract refutes, so `#mp_open` lists its specification and
contract as open and no others.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Tests.Programs.Containers

open Millipede.Lib

mp def pushPop (v : &mut (Vec UInt64 8)) (x : &UInt64) requires v.toList.length < 8
    ensures result = x ∧ v'.toList = v.toList : UInt64 := do
  Vec.push (&mut v) (&x)
  Vec.pop (&mut v)

mp def fifo (r : &mut (Ring UInt64 4)) (x : &UInt64) (y : &UInt64) requires r.toList = []
    ensures result = x ∧ r'.toList.length = 1 : UInt64 := do
  Ring.pushBack (&mut r) (&x)
  Ring.pushBack (&mut r) (&y)
  Ring.popFront (&mut r)

mp def insertFind (s : &mut (SortedVec UInt64 8)) (e : &(Keyed UInt64)) requires s.toList = []
    ensures result ≠ err () : Result Unit usize := do
  SortedVec.insert (&mut s) (&e)
  SortedVec.find (&s) e.key

-- a ring gives back the value pushed first, not the one pushed last
#guard_msgs (drop warning) in
mp def badFifo (r : &mut (Ring UInt64 4)) (x : &UInt64) (y : &UInt64) requires r.toList = []
    ensures result = y : UInt64 := do
  Ring.pushBack (&mut r) (&x)
  Ring.pushBack (&mut r) (&y)
  Ring.popFront (&mut r)

/--
info: Millipede.Tests.Programs.Containers.badFifo: [Millipede.Tests.Programs.Containers.badFifo.spec,
 Millipede.Tests.Programs.Containers.badFifo.contract]
-/
#guard_msgs in
#mp_open

end Millipede.Tests.Programs.Containers
