module

public import Millipede.Meta

/-!
# Atomic callees lent a cut slice

An atomic function may lend a cut of an exclusive place, `&mut a[lo...<hi]`, or of an exclusive
slice it holds, to an atomic callee, and `mp def` proves that on `err` the place is as it was. The
callee gives the cut's elements back unchanged, and `grind` reads the caller's write-back of them
as the array it lent by `Atomic.cut_restore` and `Atomic.toList_injective`.

`fill` is the callee. `middle` returns its result as it is, `tail` cuts the slice it holds, `append`
counts what it wrote in a second parameter on the `ok` path, and `plain` is not atomic but states
the same clause in its `ensures`, which the automation proves from the callee's contract. A call
that may give `err` after a cut was written is still refused: `twoCuts` lends two cuts in turn, and
the second may fail after the first was filled.

The suite catches a seeded bug: with the grind pattern of `Atomic.cut_restore` removed, the
theorems `middle.atomic`, `tail.atomic`, `append.atomic` and `plain.spec` are left unproved, and
`#mp_open` lists them.
-/

set_option experimental.vcgen true

namespace Millipede.TestAtomicSlice

-- set every byte of `s` to `v`, or give `err` when `s` is empty or holds `v` already
public mp def atomic fill (s : &mut [UInt8]) (v : UInt8) : Result Unit Unit := do
  if s.len == 0 then return err ()
  for i in 0...<min s.len 64 do
    if s[i] == v then return err ()
  for i in 0...<min s.len 64 do
    s[i] := v
  return ok ()

mp def atomic middle (a : &mut Arr UInt8 64) (lo hi : usize) (v : UInt8) : Result Unit Unit := do
  if hi < lo || 64 < hi then return err ()
  return fill (&mut a[lo...<hi]) v

mp def atomic tail (s : &mut [UInt8]) (lo : usize) (v : UInt8) : Result Unit Unit := do
  if s.len < lo then return err ()
  return fill (&mut s[lo...<s.len]) v

mp def atomic append (a : &mut Arr UInt8 64) (used : &mut usize) (n : usize) (v : UInt8)
    requires used ≤ 64 ensures used' ≤ 64 : Result Unit Unit := do
  if 64 - used < n then return err ()
  let start := used
  match fill (&mut a[start...<start + n]) v with
  | err e => return err e
  | ok _ =>
    used := start + n
    return ok ()

mp def plain (a : &mut Arr UInt8 64) (lo hi : usize) (v : UInt8)
    ensures ∀ e, result = err e → a' = a : Result Unit Unit := do
  if hi < lo || 64 < hi then return err ()
  return fill (&mut a[lo...<hi]) v

#check (middle.atomic)
#check (tail.atomic)
#check (append.atomic)
#check (plain.spec)

/-- error: `Millipede.TestAtomicSlice.twoCuts` is marked `atomic`, but `return fill …`, which may give `err`, can follow the call of `Millipede.TestAtomicSlice.fill`, which writes `a` when it gives `ok`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic twoCuts (a : &mut Arr UInt8 64) (v : UInt8) : Result Unit Unit := do
  match fill (&mut a[0...<8]) v with
  | err e => return err e
  | ok _ => return fill (&mut a[8...<16]) v

/-- info: every theorem of this module's functions is proved -/
#guard_msgs in
#mp_open

end Millipede.TestAtomicSlice
