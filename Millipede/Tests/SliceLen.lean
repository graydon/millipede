module

public import Millipede.Meta
public import Millipede.Target.Target
open Millipede

/-!
# Tests of the public length of a slice

A slice's length is public whatever the label of its elements, and a slice is cut only at public
bounds. `sumAll` takes a slice of secret bytes and bounds its loop by the slice's length, and
`firstOf`, `localSum`, `viaRef`, `mutLocal` and `viaRefMut` pass slices of a parameter, a local
array (even one assigned whole) and an array behind a shared or exclusive reference to it.
`clipped` cuts a slice at a secret count after releasing the count with `publicCount`, a small
function that releases.

The refusals are seeded breaches: `cutSecret` cuts a slice at a secret count, and `branchElem`
branches on a secret element of a slice whose length is public. Deleting the check in
`Meta/Label.lean` that refuses each makes its `#guard_msgs` fail. The module ends with `mp unit`,
so Core's check, which the proof covers, accepts the functions that the elaborator accepts.
-/

set_option experimental.vcgen true

@[expose] public section

namespace SliceLen

-- a slice of secret bytes has a public length, which bounds a loop
mp def sumAll (a : &[Secret UInt8]) : Secret UInt64 := do
  let mut acc := 0
  for i in 0...<min a.len 4096 do
    acc := acc +% a[i].toUInt64
  acc

-- the length of a slice of secret bytes is public
mp def lenOf (a : &[Secret UInt8]) : usize := a.len

-- a slice of a slice parameter at public bounds is passed to a slice parameter
mp def firstOf (a : &[Secret UInt8]) (n : usize) requires n ≤ a.len : Secret UInt64 :=
  sumAll (&a[0...<n])

-- a slice of a secret array bound by `let`, at public bounds, is passed to a slice parameter
mp def localSum (k : Secret UInt8) : Secret UInt64 := do
  let mut buf : Arr (Secret UInt8) 4 := .replicate _ 0
  buf[0] := k
  buf[3] := k
  sumAll (&buf[1...<4])

-- a slice of an array behind a shared reference has public length and passes to a slice parameter
mp def viaRef (r : &Arr (Secret UInt8) 4) : Secret UInt64 :=
  sumAll (&r[1...<4])

-- a slice of a secret `let mut` array assigned whole still has public length
mp def mutLocal (k : Secret UInt8) : Secret UInt64 := do
  let mut buf : Arr (Secret UInt8) 4 := .replicate _ 0
  let acc := sumAll (&buf[0...<2])
  buf := #v[k, k, k, k]
  acc +% sumAll (&buf[1...<4])

-- a slice of an array behind an exclusive reference
mp def viaRefMut (r : &mut Arr (Secret UInt8) 4) (k : Secret UInt8) : Secret UInt64 := do
  r[0] := k
  sumAll (&r[0...<4])

/-- error: in `SliceLen.cutSecret`, a bound of a slice, whose length is public, has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
mp def cutSecret (a : &[Secret UInt8]) (n : Secret usize) requires n ≤ a.len : Secret UInt64 :=
  sumAll (&a[0...<n])

-- a count released in a small function of its own
mp def publicCount (n : Secret usize) : usize := declassify n

-- the same cut, at a count that has been released
mp def clipped (a : &[Secret UInt8]) (n : Secret usize) : Secret UInt64 := do
  let m := publicCount n
  if m ≤ a.len then
    return sumAll (&a[0...<m])
  0

/-- error: in `SliceLen.branchElem`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
mp def branchElem (a : &[Secret UInt8]) requires 1 ≤ a.len : UInt64 :=
  if a[0] == 0 then 1 else 0

end SliceLen

mp unit
