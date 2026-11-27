module

public import Examples.Httpd.OutBuf
public import Examples.Httpd.Spec
public import Millipede.Lib.Slice
meta import Millipede.Lib.Slice
-- The flow checker walks the body of `Slice.reverse`, which is checked under no policy.
import all Millipede.Lib.Slice

@[expose] public section

/-!
# Decimal numbers in an output buffer

`OutBuf.putDec o v` appends the decimal digits of `v` to the output buffer `o`, and `decLen v` is
their number. The digits are computed from the right into a local array of 20 bytes, the most a
word needs, reversed in place, and appended as a slice. The loop runs at most 20 times, so at
most 20 digits are written, and the code tests that bound again rather than carry it as a loop
invariant.
-/

namespace Httpd

open Millipede Millipede.Format Millipede.Lib Std.WP

mp policy httpdPol

set_option experimental.vcgen true

set_option mp.autoSpec false in
/-- The number of decimal digits of `v`. -/
mp def decLen (v : UInt64) ensures 1 ≤ result ∧ result ≤ 20 : UInt64 := do
  let mut x := v
  let mut c : UInt64 := 0
  for _ in 0...<20 do
    x := x / 10
    c := c +% 1
    if x == 0 then break
  if c == 0 then 1 else c

mp prove decLen.spec := by
  intro v
  mp_auto invariants
  · fun done _ (c, _, _) => c ≤ done.length

section
variable (cap : Nat) (hcap : cap < 2 ^ 32)
include hcap

set_option mp.autoSpec false in
/-- Append the decimal digits of `v`, when they fit. -/
mp def OutBuf.putDec (o : &mut OutBuf cap) (v : UInt64)
    requires o.Inv
    ensures o'.Inv ∧ o'.pos = o.pos : Unit := do
  let mut d : Arr UInt8 20 := Vector.replicate 20 0
  let mut c : UInt64 := 0
  let mut x := v
  for i in 0...<20 do
    d[i] := (x % 10).toUInt8 +% '0'
    x := x / 10
    c := i.toUInt64 +% 1
    if x == 0 then break
  let m := if c > 20 then 20 else c
  let _ := Slice.reverse (&mut d[0...<m.toUsize])
  OutBuf.put (&mut o) (&d[0...<m.toUsize])

mp prove OutBuf.putDec.spec := by
  intro o v
  vcgen [OutBuf.putDec] invariants
  · fun _ _ _ => True
  all_goals (try simp only [UInt64.sub_zero, UInt64.reduceToNat, vview_isFull] at *)
  all_goals grind [OutBuf.Inv]

end

end Httpd
