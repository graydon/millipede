module

public import Millipede.Meta
public import Millipede.Tests.Meta
open Millipede

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Tests.RefLet

/- A reference bound by `let` is an alias of the place it borrows, so it is passed on and written
through as the place is. A seeded bug is to bind it as a value again: the first three functions
then fail `denote_eq` and `safe`, as `doc/decisions/types.md` records. -/

mp def viaLet (a : UInt64) (b : UInt64) : UInt64 := do
  let mut x := a
  let mut y := b
  let r := &mut x
  swap (&mut r) (&mut y)
  return x

mp def viaLetMut (a : UInt64) (b : UInt64) : UInt64 := do
  let mut x := a
  let mut y := b
  let mut r := &mut x
  swap (&mut r) (&mut y)
  return x

mp def writeThrough (a : UInt64) : UInt64 := do
  let mut x := a
  let r := &mut x
  r := 7
  return x

mp def readShared (a : UInt64) requires a < 100 : UInt64 := do
  let x := a
  let r := &x
  return r + 1

/-- error: `r` names a place through a shared borrow, through which nothing is written; borrow it with `&mut` to write it -/
#guard_msgs (error) in
mp def writeShared (a : UInt64) : UInt64 := do
  let mut x := a
  let r := &x
  r := 7
  return x

end Millipede.Tests.RefLet
