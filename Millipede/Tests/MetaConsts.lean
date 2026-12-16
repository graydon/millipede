module

public import Millipede.Meta

/-!
# Named constants in contracts

A size or limit is a named constant, such as `cap` below, and a contract or a loop invariant that
names it is proved as if it held the number: `mp def` states the contract with each named
constant's value, and `mp_vcgen` reads each named constant of a goal as its value, so `omega`, which
would read the name as an unknown, reads the number. `total` names `cap` and `step` in its contract, its loop's bound and its invariant, and its
proof is the one it would have with numerals. `next` names `limit`, and `mp def` proves it without
help.

The suite catches seeded bugs: a constant whose value breaks the contract leaves the proof
unproved.
-/

set_option experimental.vcgen true

namespace Millipede.TestConsts

open Millipede

/-- The most steps of `total`. -/
public abbrev cap : Nat := 1000

/-- What one step of `total` adds. -/
public abbrev step : Nat := 3

/-- The most that `total` gives, a constant computed from two others. -/
public abbrev most : Nat := step * cap

/-- The bound below which `next` takes its argument. -/
public abbrev limit : Nat := 100

set_option mp.autoProve false in
mp def total (n : usize) ensures result = step * min n cap ∧ result ≤ most : usize := do
  let mut s : usize := 0
  for i in 0...<min n cap invariant pref _ => s' = step * min pref.length n do
    s := s + step
  s

-- the proof names no constant of the program
mp prove total by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [Range.toList, sizeMax] <;> omega
  mp_case loop_exit => simp_all [Range.toList, total.Post]; omega
  all_goals grind

-- proved by `mp def` alone
mp def next (x : UInt64) requires x < limit ensures result ≤ limit : UInt64 := x + 1

/-- info: Millipede.TestConsts.next.spec (x : UInt64) : ⦃ next.Pre x ⦄ next x ⦃ fun __mp_r => next.Post x __mp_r ⦄ -/
#guard_msgs in
#check next.spec

/-! The seeded bugs. -/

/-- A bound too large for a word, so that `x + 1` may overflow. -/
public abbrev wrongLimit : Nat := 2 ^ 64

-- `x + 1` overflows for `x = 2 ^ 64 - 1`, which `wrongLimit` admits, so the proof fails
#guard_msgs (drop warning) in
public mp def overflows (x : UInt64) requires x < wrongLimit : UInt64 := x + 1

/-- error: Unknown constant `Millipede.TestConsts.overflows.spec` -/
#guard_msgs in
#check overflows.spec

/-- A step that disagrees with `step`. -/
public abbrev wrongStep : Nat := 4

-- the loop adds `step` and the invariant says `wrongStep`, so `loop_step` is false
set_option mp.autoProve false in
public mp def wrongTotal (n : usize) ensures result = wrongStep * min n cap : usize := do
  let mut s : usize := 0
  for i in 0...<min n cap invariant pref _ => s' = wrongStep * min pref.length n do
    s := s + step
  s

#guard_msgs (drop error) in
mp prove wrongTotal by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [Range.toList, sizeMax] <;> omega
  mp_case loop_exit => simp_all [Range.toList, wrongTotal.Post]
  all_goals grind

/-- error: Unknown constant `Millipede.TestConsts.wrongTotal.spec` -/
#guard_msgs in
#check wrongTotal.spec

end Millipede.TestConsts
