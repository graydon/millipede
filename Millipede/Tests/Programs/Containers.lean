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

mp def fifoWrap (r : &mut (Ring UInt64 2)) (x y z : &UInt64) requires r.toList = []
    ensures result = true ∧ r'.toList = [] : Bool := do
  Ring.pushBack (&mut r) (&x)
  Ring.pushBack (&mut r) (&y)
  let a := Ring.popFront (&mut r)
  Ring.pushBack (&mut r) (&z)
  let b := Ring.popFront (&mut r)
  let c := Ring.popFront (&mut r)
  a == x && b == y && c == z

mp def fifoPeek (r : &mut (Ring UInt64 4)) (x : &UInt64)
    requires 0 < r.toList.length ∧ r.toList.length < 4
    ensures result = true ∧ r'.toList.length = r.toList.length : Bool := do
  let p := Ring.peekFront (&r)
  let q := Ring.popFront (&mut r)
  Ring.pushBack (&mut r) (&x)
  p == q

mp def fifoGet (r : &mut (Ring UInt64 2)) (x y z : &UInt64) requires r.toList = []
    ensures result = y ∧ r'.toList.length = 2 : UInt64 := do
  Ring.pushBack (&mut r) (&x)
  Ring.pushBack (&mut r) (&y)
  let _ := Ring.popFront (&mut r)
  Ring.pushBack (&mut r) (&z)
  Ring.get (&r) 0

mp def insertFind (s : &mut (SortedVec UInt64 8)) (e : &(Keyed UInt64))
    requires s.toList.length < 8
    ensures result ≠ err () ∧ Keyed.Sorted s'.toList ∧
      s'.toList.length = s.toList.length + 1 : Result Unit usize := do
  SortedVec.insert (&mut s) (&e)
  SortedVec.find (&s) e.key

mp def popFirstMin (s : &mut (SortedVec UInt64 8)) requires 0 < s.toList.length
    ensures (∀ e ∈ s'.toList, result.key ≤ e.key) ∧
      Keyed.Sorted s'.toList : Keyed UInt64 := do
  SortedVec.popFirst (&mut s)

mp def insertRemove (s : &mut (SortedVec UInt64 8)) (e : &(Keyed UInt64))
    requires s.toList.length < 8
    ensures Keyed.Sorted s'.toList ∧ s'.toList.length = s.toList.length : Unit := do
  SortedVec.insert (&mut s) (&e)
  match SortedVec.find (&s) e.key with
  | err _ => return ()
  | ok i =>
    let _ := SortedVec.remove (&mut s) i
    return ()

-- a ring gives back the value pushed first, not the one pushed last
#guard_msgs (drop warning) in
public mp def badFifo (r : &mut (Ring UInt64 4)) (x : &UInt64) (y : &UInt64) requires r.toList = []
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
