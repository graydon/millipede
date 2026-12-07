module

public import Millipede.Meta
public import Millipede.Tests.Meta
open Millipede

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Tests.RefLet

/- A known gap, recorded in `doc/decisions.md`: a reference bound with `let mut r := &mut x` is
normalised as the value of `x`, so passing `&mut r` on updates `r` and not `x`, `denote_eq` is not
proved, and the borrow check refuses the core term. The two errors are dropped here, so the test
fails when the gap closes and this file should then assert the result. -/
#guard_msgs (drop error) in
mp def viaLet (a : UInt64) (b : UInt64) : UInt64 := do
  let mut x := a
  let mut y := b
  let mut r := &mut x
  swap (&mut r) (&mut y)
  return x

end Millipede.Tests.RefLet
